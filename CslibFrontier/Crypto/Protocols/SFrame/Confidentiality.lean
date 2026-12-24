/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.AE
public import CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.PMFSwap

/-!
# Multi-User Real-or-Random Confidentiality for RFC 9605 SFrame (`mu-IND$-CPA`)

This module formalizes multi-user real-or-random chosen-plaintext confidentiality (`mu-IND$-CPA`)
for RFC 9605 SFrame under unique `(KID, CTR)` pairs, reducing multi-user SFrame confidentiality
directly to:
1. PRF security of `HKDF-Extract` (`1` query per user),
2. PRF security of `HKDF-Expand` on domain-separated key and salt labels (`2` queries per user),
3. Single-user nonce-respecting `IND$-CPA` security of the base AEAD (`Cslib.Crypto.NonceCipher`),
   which is connected directly to `NonceCipher.aeRealExperiment` / `NonceCipher.aeIdealExperiment`
   via `baseIndDollarAdv_eq_aeAdv`.

## Security model and scope

* **Multi-user SFrame `mu-IND$-CPA` games (`sframeMuIndDollarReal`, `sframeMuIndDollarIdeal`):**
  Models `u` independent SFrame senders (`Fin u`), each holding an independent uniform base key
  `base_key_i` from which `prk_i = extract base_key_i extractLabel`,
  `aead_key_i = toAeadKey (expand prk_i (keyLabel i))`, and
  `salt_i = toSalt (expand prk_i (saltLabel i))` are derived. On each encryption query
  `(user, ctr, aad, pt)`:
  - If `ok`, `validMsg pt`, and `(user, ctr) ∉ seen`, the real oracle returns
    `some (baseAead.encrypt aead_key_user pt aad (deriveNonce salt_user ctr))` while the ideal
    oracle returns `some ct` for a fresh random ciphertext `ct ← sampleCt pt`, recording
    `(user, ctr) :: seen`.
  - On any inadmissible message or repeated `(user, ctr)`, both worlds latch `ok := false`,
    return `none`, and output `ok && guess = false` at the end.
* **Nonce uniqueness preservation:** Whenever `∀ s, Set.InjOn (S.deriveNonce s) validCtr` (proved
  for RFC 9605 salt-XOR nonces on `ctr < 256 ^ nonceLen` in `Spec.lean` via
  `deriveNonce_injective`) and every adversary query uses a counter in `validCtr`, uniqueness of
  `(j, ctr)` guarantees that user `j`'s base AEAD hybrid reduction `sframeMuCpaToBaseAead` never
  repeats a nonce against the single-user base AEAD oracle, including when `CTR = ℕ` and
  `Nonce = FixedBytes 12`.
* **Fair-coin sampler parameterization and lazy PRF hops:** All three reductions
  (`sframeMuCpaToExtract`, `sframeMuCpaToExpand`, `sframeMuCpaToBaseAead`) take explicit `ProbComp`
  samplers, and `advantage_sframeMuIndDollar_le` uses lazy-cache `PRF.prfAdvantage` so
  `ExtractLabel` and `ExpandLabel` need only `[DecidableEq]` (matching `List Byte` in `Spec.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.SFrameAeadScheme`: abstract RFC 9605 SFrame AEAD
  scheme (`extract`, `expand`, `toAeadKey`, `toSalt`, `deriveNonce`, `baseAead`, `validMsg`).
* `Cslib.Crypto.Protocols.SFrame.BaseCpaState`,
  `Cslib.Crypto.Protocols.SFrame.baseIndDollarReal`,
  `Cslib.Crypto.Protocols.SFrame.baseIndDollarIdeal`,
  `Cslib.Crypto.Protocols.SFrame.baseIndDollarAdv`: single-user nonce-respecting `IND$-CPA` games
  and advantage for a `NonceCipher`, plus `indDollarToAE` embedding into `NonceCipher.AE`.
* `Cslib.Crypto.Protocols.SFrame.MuCpaState`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuIndDollarReal`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuIndDollarIdeal`: multi-user SFrame `mu-IND$-CPA` games.
* `Cslib.Crypto.Protocols.SFrame.sframeMuCpaToExtract`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuCpaToExpand`,
  `Cslib.Crypto.Protocols.SFrame.sframeMuCpaToBaseAead`: explicit per-user hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.SFrame.baseIndDollarAdv_eq_aeAdv`: `baseIndDollarAdv` equals the
  advantage of `indDollarToAE A` in `NonceCipher.aeRealExperiment` vs `aeIdealExperiment`.
* `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeMuCpaToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeMuCpaToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeMuCpaToBaseAead`: exact query bounds (`1`,
  `2`, and `q`).
* `Cslib.Crypto.Protocols.SFrame.advantage_sframeMuIndDollar_le`: concrete multi-user `mu-IND$-CPA`
  reduction bounding SFrame confidentiality by
  `∑ j, Adv_Extract + ∑ j, Adv_Expand + ∑ j, Adv_{IND$-CPA}(baseAead)`.

## References

* E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
  Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024, Sections
  4.4, 4.5, and 7 (primary text verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 5.5, and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## 1. Single-User Nonce-Respecting `IND$-CPA` for `NonceCipher` -/

/-- Challenger state for single-user nonce-respecting `IND$-CPA` over a `NonceCipher`. -/
structure BaseCpaState (Nonce : Type) where
  /-- `true` while every query so far satisfied `validMsg` and used a fresh nonce. -/
  ok : Bool
  /-- Nonces already used in admitted encryption queries. -/
  seen : List Nonce
  deriving DecidableEq

/-- Single-user real-world `IND$-CPA` experiment for a `NonceCipher`. -/
@[expose] def baseIndDollarReal {AEADKey PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (E : NonceCipher AEADKey PT AAD CT Nonce) (sampleKey : ProbComp AEADKey)
    (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    ProbComp Bool := do
  let k ← sampleKey
  let (guess, st) ← (A.runState fun q st =>
    if st.ok && validMsg q.msg && decide (q.nonce ∉ st.seen) then
      pure (some (E.encrypt k q.msg q.ad q.nonce), ⟨true, q.nonce :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)).run (⟨true, []⟩ : BaseCpaState Nonce)
  return (st.ok && guess)

/-- Single-user ideal-world `IND$-CPA` experiment sampling random ciphertexts via `sampleCt`. -/
@[expose] def baseIndDollarIdeal {PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (sampleCt : PT → ProbComp CT) (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    ProbComp Bool := do
  let (guess, st) ← (A.runState fun q st =>
    if st.ok && validMsg q.msg && decide (q.nonce ∉ st.seen) then do
      let ct ← sampleCt q.msg
      return (some ct, ⟨true, q.nonce :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)).run (⟨true, []⟩ : BaseCpaState Nonce)
  return (st.ok && guess)

/-- Single-user nonce-respecting `IND$-CPA` distinguishing advantage of `A` against `E`. -/
@[expose] noncomputable def baseIndDollarAdv {AEADKey PT AAD CT Nonce : Type} [DecidableEq Nonce]
    (E : NonceCipher AEADKey PT AAD CT Nonce) (sampleKey : ProbComp AEADKey)
    (sampleCt : PT → ProbComp CT) (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (baseIndDollarReal E sampleKey validMsg A))
    (ProbComp.eval (baseIndDollarIdeal sampleCt validMsg A))

/-- Query handler forwarding an encryption query `q` onto the `Sum.inl` channel of
`NonceCipher.AE`. -/
@[expose] def indDollarToAEHandler {PT AAD CT Nonce : Type}
    (q : NonceCipher.EncQuery PT AAD Nonce) :
    ProbOracleComp
      (Sum.elim (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
        (fun _ : NonceCipher.DecQuery CT AAD Nonce => Option PT)) (Option CT) :=
  ProbOracleComp.query
    (spec := Sum.elim (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
      (fun _ : NonceCipher.DecQuery CT AAD Nonce => Option PT))
    (Sum.inl q)

/-- Embed an encryption-only `IND$-CPA` adversary as a two-channel `NonceCipher.AE` adversary
issuing only `Sum.inl` encryption queries. -/
@[expose] def indDollarToAE {PT AAD CT Nonce : Type}
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    ProbOracleComp
      (Sum.elim (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
        (fun _ : NonceCipher.DecQuery CT AAD Nonce => Option PT)) Bool :=
  ProbOracleComp.simulate indDollarToAEHandler A

/-- `indDollarToAE` preserves external query budgets `1:1`. -/
theorem isQueryBounded_indDollarToAE {PT AAD CT Nonce : Type} {q : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool}
    (hQ : A.IsQueryBounded q) :
    (indDollarToAE A).IsQueryBounded q := by
  unfold indDollarToAE ProbOracleComp.simulate
  rw [OracleComp.substitute_eq_interpret]
  refine hQ.interpret fun req => ?_
  rcases req with m | encQ
  · exact ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin m)
  · exact ProbOracleComp.IsQueryBounded.query (Sum.inl encQ)

private theorem eval_indDollarToAE_proj {PT AAD CT Nonce S : Type}
    (oAE : (q : NonceCipher.EncQuery PT AAD Nonce ⊕ NonceCipher.DecQuery CT AAD Nonce) →
      StateT S ProbComp
        (Sum.elim (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
          (fun _ : NonceCipher.DecQuery CT AAD Nonce => Option PT) q))
    (oBase : NonceCipher.EncQuery PT AAD Nonce → StateT (BaseCpaState Nonce) ProbComp (Option CT))
    (proj : S → BaseCpaState Nonce) (s₀ : S) (hs₀ : proj s₀ = ⟨true, []⟩)
    (hstep : ∀ q st,
      (ProbComp.eval (oAE (Sum.inl q) st)).map (Prod.map id proj) =
        ProbComp.eval (oBase q (proj st)))
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    (ProbOracleComp.runWith (fun q st => ProbComp.eval (oBase q st)) A ⟨true, []⟩).bind
        (fun p => PMF.pure (p.2.ok && p.1)) =
      (ProbOracleComp.runWith (fun q st => ProbComp.eval (oAE q st)) (indDollarToAE A) s₀).map
        (fun p => (proj p.2).ok && p.1) := by
  have hsim :
      (ProbOracleComp.runWith (fun q st => ProbComp.eval (oAE q st))
        (indDollarToAE A) s₀).map (Prod.map id proj) =
      ProbOracleComp.runWith (fun q st => ProbComp.eval (oBase q st)) A ⟨true, []⟩ := by
    rw [indDollarToAE, ProbOracleComp.runWith_simulate, ← hs₀]
    refine ProbOracleComp.runWith_map_state _ _ proj (fun q st => ?_) A s₀
    have hq := ProbOracleComp.runWith_query (fun q st => ProbComp.eval (oAE q st)) (Sum.inl q) st
    exact (congrArg (PMF.map (Prod.map id proj)) hq).trans (hstep q st)
  have hfin := congrArg (PMF.map fun p => p.2.ok && p.1) hsim
  rw [PMF.map_comp] at hfin
  simpa only [Function.comp_def, Prod.map, id_eq, PMF.map] using hfin.symm

/-- **Connection to canonical `NonceCipher.AE`**: single-user `baseIndDollarAdv` equals the
distinguishing advantage of `indDollarToAE A` between `NonceCipher.aeRealExperiment` and
`NonceCipher.aeIdealExperiment`. -/
theorem baseIndDollarAdv_eq_aeAdv {AEADKey PT AAD CT Nonce : Type}
    [DecidableEq CT] [DecidableEq AAD] [DecidableEq Nonce]
    (E : NonceCipher AEADKey PT AAD CT Nonce) (sampleKey : ProbComp AEADKey)
    (sampleCt : PT → ProbComp CT) (validMsg : PT → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool) :
    baseIndDollarAdv E sampleKey sampleCt validMsg A =
      Game.advantage
        (ProbComp.eval (E.aeRealExperiment sampleKey validMsg (fun _ => true) (indDollarToAE A)))
        (ProbComp.eval
          (NonceCipher.aeIdealExperiment sampleCt validMsg (fun _ => true) (indDollarToAE A))) := by
  have hreal :
      ProbComp.eval (baseIndDollarReal E sampleKey validMsg A) =
        ProbComp.eval
          (E.aeRealExperiment sampleKey validMsg (fun _ => true) (indDollarToAE A)) := by
    rw [NonceCipher.eval_aeRealExperiment]
    simp only [baseIndDollarReal, pmf_norm, ProbOracleComp.eval_runState]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    refine eval_indDollarToAE_proj (E.aeRealOracle validMsg (fun _ => true) k) _
      (fun st => ⟨st.ok, st.seenNonces⟩) ⟨true, [], []⟩ rfl (fun q st => ?_) A
    simp only [NonceCipher.aeRealOracle, Bool.and_true]
    split_ifs <;> simp
  have hideal :
      ProbComp.eval (baseIndDollarIdeal sampleCt validMsg A) =
        ProbComp.eval
          (NonceCipher.aeIdealExperiment sampleCt validMsg (fun _ => true) (indDollarToAE A)) := by
    rw [NonceCipher.eval_aeIdealExperiment]
    simp only [baseIndDollarIdeal, pmf_norm, ProbOracleComp.eval_runState]
    refine eval_indDollarToAE_proj
      (NonceCipher.aeIdealOracle (D := AAD) sampleCt validMsg (fun _ => true)) _
      (fun st => ⟨st.ok, st.seenNonces⟩) ⟨true, []⟩ rfl (fun q st => ?_) A
    simp only [NonceCipher.aeIdealOracle, Bool.and_true]
    split_ifs <;> simp [pmf_norm]
  rw [baseIndDollarAdv, hreal, hideal]

/-! ## 2. Multi-User SFrame `mu-IND$-CPA` Scheme and Games -/

/-- Abstract RFC 9605 SFrame AEAD scheme with `u` users, `HKDF-Extract`, `HKDF-Expand`, salt-XOR
nonce derivation, and a deterministic `NonceCipher` base AEAD. -/
structure SFrameAeadScheme (u : ℕ)
    (BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type) where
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
  /-- Extract the base AEAD key from expanded key material. -/
  toAeadKey : KeyOut → AEADKey
  /-- Extract the `Nn`-byte salt from expanded salt material. -/
  toSalt : KeyOut → Salt
  /-- Salt-XOR counter nonce derivation `salt ⊕ I2OSP(ctr, Nn)` (RFC 9605 Section 4.4.3). -/
  deriveNonce : Salt → CTR → Nonce
  /-- Underlying deterministic nonce-based AEAD cipher. -/
  baseAead : NonceCipher AEADKey PT AAD CT Nonce
  /-- Admissible plaintext predicate (e.g. bounded/fixed frame length). -/
  validMsg : PT → Bool

/-- Multi-user SFrame `mu-IND$-CPA` challenger state enforcing unique `(user, ctr)` pairs. -/
structure MuCpaState (u : ℕ) (CTR : Type) where
  /-- `true` while every encryption query so far was admissible and used a fresh `(user, ctr)`. -/
  ok : Bool
  /-- `(user, ctr)` pairs already encrypted. -/
  seen : List (Fin u × CTR)
  deriving DecidableEq

/-- Multi-user `mu-IND$-CPA` adversary type issuing `(user, ctr, aad, pt)` queries and receiving
`Option CT` replies (`none` on admissibility or `(user, ctr)`-uniqueness failure). -/
abbrev MuIndDollarAdversary (u : ℕ) (CTR AAD PT CT : Type) : Type :=
  ProbOracleComp (fun _ : MuEncQuery u CTR AAD PT => Option CT) Bool

section MultiUserConfidentiality

variable {u : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

/-- Stateful multi-user SFrame real-world `mu-IND$-CPA` oracle for `(aeadKeys, salts)`. -/
@[expose] def sframeMuRealOracle [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) (q : MuEncQuery u CTR AAD PT) :
    StateT (MuCpaState u CTR) ProbComp (Option CT)
  | st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then
      let nonce := S.deriveNonce (salts q.user) q.ctr
      pure (some (S.baseAead.encrypt (aeadKeys q.user) q.pt q.aad nonce),
        ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- Run a `mu-IND$-CPA` adversary against fixed `(aeadKeys, salts)` and return `st.ok && guess`. -/
@[expose] def sframeMuRealRunWith [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt)
    (A : MuIndDollarAdversary u CTR AAD PT CT) : ProbComp Bool := do
  let (guess, st) ← (A.runState (sframeMuRealOracle S aeadKeys salts)).run ⟨true, []⟩
  return (st.ok && guess)

/-- **Multi-user RFC 9605 SFrame real-world `mu-IND$-CPA` experiment**:
samples `u` independent base keys via `sampleBaseKey`, derives each user's `(aeadKey, salt)`
through `S.extract` and `S.expand`, and runs `A` under unique-`(user, ctr)` enforcement. -/
@[expose] def sframeMuIndDollarReal [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp Bool := do
  let baseKeys ← OracleComp.replicateFin u sampleBaseKey
  let prks : Fin u → PRK := fun i => S.extract (baseKeys i) S.extractLabel
  let aeadKeys : Fin u → AEADKey := fun i => S.toAeadKey (S.expand (prks i) (S.keyLabel i))
  let salts : Fin u → Salt := fun i => S.toSalt (S.expand (prks i) (S.saltLabel i))
  sframeMuRealRunWith S aeadKeys salts A

/-- **Multi-user RFC 9605 SFrame ideal-world `mu-IND$-CPA` experiment**:
answers every admissible unique-`(user, ctr)` query with an independent draw from `sampleCt`. -/
@[expose] def sframeMuIndDollarIdeal [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) : ProbComp Bool := do
  let (guess, st) ← (A.runState fun q st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then do
      let ct ← sampleCt q.pt
      return (some ct, ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)).run (⟨true, []⟩ : MuCpaState u CTR)
  return (st.ok && guess)

/-! ## 3. Explicit Fair-Coin-Compatible Hybrid Reductions -/

/-- **Hop 1 reduction (`Extract` PRF)**: replaces user `j`'s `S.extract` call with `1` external
PRF query. -/
@[expose] def sframeMuCpaToExtract [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (samplePRK : ProbComp PRK) (j : Fin u)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExtractLabel => PRK) Bool := do
  let baseKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleBaseKey)
  let prks ← ProbOracleComp.sample (OracleComp.replicateFin u samplePRK)
  let prkJ ← ProbOracleComp.query (spec := fun _ : ExtractLabel => PRK) S.extractLabel
  let effPRKs : Fin u → PRK := fun i =>
    if i.val < j.val then prks i else if i = j then prkJ else S.extract (baseKeys i) S.extractLabel
  let aeadKeys : Fin u → AEADKey := fun i => S.toAeadKey (S.expand (effPRKs i) (S.keyLabel i))
  let salts : Fin u → Salt := fun i => S.toSalt (S.expand (effPRKs i) (S.saltLabel i))
  ProbOracleComp.sample (sframeMuRealRunWith S aeadKeys salts A)

/-- `sframeMuCpaToExtract` makes at most `1` external `Extract` PRF query. -/
theorem isQueryBounded_sframeMuCpaToExtract [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (samplePRK : ProbComp PRK) (j : Fin u)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    (sframeMuCpaToExtract S sampleBaseKey samplePRK j A).IsQueryBounded 1 := by
  unfold sframeMuCpaToExtract
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query S.extractLabel)
        fun _ => ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- **Hop 2 reduction (`Expand` PRF)**: replaces user `j`'s two `S.expand` calls (`keyLabel j` and
`saltLabel j`) with `2` external PRF queries. -/
@[expose] def sframeMuCpaToExpand [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (samplePRK : ProbComp PRK) (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExpandLabel => KeyOut) Bool := do
  let prks ← ProbOracleComp.sample (OracleComp.replicateFin u samplePRK)
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin u sampleSalt)
  let kOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.keyLabel j)
  let sOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.saltLabel j)
  let effKeys : Fin u → AEADKey := fun i =>
    if i.val < j.val then aeadKeys i
    else if i = j then S.toAeadKey kOut
    else S.toAeadKey (S.expand (prks i) (S.keyLabel i))
  let effSalts : Fin u → Salt := fun i =>
    if i.val < j.val then salts i
    else if i = j then S.toSalt sOut
    else S.toSalt (S.expand (prks i) (S.saltLabel i))
  ProbOracleComp.sample (sframeMuRealRunWith S effKeys effSalts A)

/-- `sframeMuCpaToExpand` makes at most `2` external `Expand` PRF queries. -/
theorem isQueryBounded_sframeMuCpaToExpand [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (samplePRK : ProbComp PRK) (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A).IsQueryBounded 2 := by
  unfold sframeMuCpaToExpand
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query (S.keyLabel j))
          fun _ => OracleComp.IsCostBounded.bind
            (ProbOracleComp.IsQueryBounded.query (S.saltLabel j)) fun _ =>
              ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- Stateful handler for the `j`-th user base-AEAD `IND$-CPA` hybrid reduction: answers users `< j`
with `sampleCt`, forwards user `j` to the external base AEAD oracle with nonce
`S.deriveNonce (salts j) q.ctr`, and encrypts users `> j` locally with `aeadKeys`. -/
@[expose] def sframeMuCpaBaseHandler [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) (sampleCt : PT → ProbComp CT)
    (j : Fin u) (q : MuEncQuery u CTR AAD PT) :
    StateT (MuCpaState u CTR)
      (ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)) (Option CT)
  | st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then
      if q.user.val < j.val then do
        let ct ← ProbOracleComp.sample (sampleCt q.pt)
        return (some ct, ⟨true, (q.user, q.ctr) :: st.seen⟩)
      else if q.user = j then do
        let ctOpt ← ProbOracleComp.query
          (spec := fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT)
          ⟨q.pt, q.aad, S.deriveNonce (salts j) q.ctr⟩
        return (ctOpt, ⟨true, (q.user, q.ctr) :: st.seen⟩)
      else
        let nonce := S.deriveNonce (salts q.user) q.ctr
        pure (some (S.baseAead.encrypt (aeadKeys q.user) q.pt q.aad nonce),
          ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- **Hop 3 reduction (base AEAD `IND$-CPA`)**: replaces user `j`'s base AEAD encryptions with
the external single-user `IND$-CPA` challenger, preserving `(user, ctr)` uniqueness and `1:1` query
budgets. -/
@[expose] def sframeMuCpaToBaseAead [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool := do
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin u sampleSalt)
  let (guess, st) ←
    (ProbOracleComp.simulateState (sframeMuCpaBaseHandler S aeadKeys salts sampleCt j) A).run
      ⟨true, []⟩
  return (st.ok && guess)

/-- `sframeMuCpaToBaseAead` preserves external query budgets `1:1`. -/
theorem isQueryBounded_sframeMuCpaToBaseAead [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u)
    {A : MuIndDollarAdversary u CTR AAD PT CT} {q : ℕ} (hQ : A.IsQueryBounded q) :
    (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A).IsQueryBounded q := by
  unfold sframeMuCpaToBaseAead
  refine ProbOracleComp.isCostBounded_sample_bind fun aeadKeys =>
    ProbOracleComp.isCostBounded_sample_bind fun salts => ?_
  have hrun := ProbOracleComp.simulateState_isQueryBounded (k := 1)
    (sframeMuCpaBaseHandler S aeadKeys salts sampleCt j)
    (fun req st => by
      simp only [sframeMuCpaBaseHandler]
      split_ifs
      · exact (ProbOracleComp.isCostBounded_sample_bind (cost := fun _ => 1) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · exact (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1)
    hQ ⟨true, []⟩
  simpa only [one_mul] using hrun.bind_pure

/-! ## 4. Hybrid Proof Steps and Main `mu-IND$-CPA` Bound -/

private noncomputable def cpaExtractHybrid [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : MuIndDollarAdversary u CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → BaseKey)).bind fun baseKeys =>
    (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
      let effPRKs := Game.hybridFamily (fun i => S.extract (baseKeys i) S.extractLabel) prks j
      let aeadKeys : Fin u → AEADKey := fun i => S.toAeadKey (S.expand (effPRKs i) (S.keyLabel i))
      let salts : Fin u → Salt := fun i => S.toSalt (S.expand (effPRKs i) (S.saltLabel i))
      ProbComp.eval (sframeMuRealRunWith S aeadKeys salts A)

private theorem eval_sframeMuIndDollarReal_eq_hybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (sframeMuIndDollarReal S sampleBaseKey A) = cpaExtractHybrid S A 0 := by
  simp only [sframeMuIndDollarReal, cpaExtractHybrid, Game.hybridFamily_zero, ProbComp.eval_bind,
    ProbComp.eval_replicateFin, hBase, PMF.pi_uniformOfFintype, PMF.bind_const]

private theorem eval_real_sframeMuCpaToExtract [DecidableEq CTR] [DecidableEq ExtractLabel]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval
        (PRF.prfExperiment sampleBaseKey S.extract
          (sframeMuCpaToExtract S sampleBaseKey samplePRK j A) false) =
      cpaExtractHybrid S A j.val := by
  simp only [PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, sframeMuCpaToExtract,
    cpaExtractHybrid, ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin, hBase, hPRK,
    PMF.pi_uniformOfFintype]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with k baseKeys prks
  have heff := Game.hybridFamily_step_real j k baseKeys prks (fun _ b => S.extract b S.extractLabel)
  simp only [congrFun heff]

private theorem eval_ideal_sframeMuCpaToExtract [DecidableEq CTR] [DecidableEq ExtractLabel]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval
        (PRF.prfExperiment sampleBaseKey S.extract
          (sframeMuCpaToExtract S sampleBaseKey samplePRK j A) true) =
      cpaExtractHybrid S A (j.val + 1) := by
  simp only [PRF.prfExperiment, ↓reduceIte, sframeMuCpaToExtract, cpaExtractHybrid,
    ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbComp.eval_replicateFin, hBase,
    hPRK, PMF.pi_uniformOfFintype, memoize, List.lookup_nil,
    ProbComp.eval_uniform, pmf_norm, PMF.map_id']
  conv_rhs =>
    enter [2, baseKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with baseKeys prkJ prks
  have heff := Game.hybridFamily_step_ideal j prkJ prks
    (fun i => S.extract (baseKeys i) S.extractLabel)
  simp only [congrFun heff]

private noncomputable def cpaExpandHybrid [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : MuIndDollarAdversary u CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
    (PMF.uniformOfFintype (Fin u → AEADKey)).bind fun aeadKeys =>
      (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
        let effKeys := Game.hybridFamily
          (fun i => S.toAeadKey (S.expand (prks i) (S.keyLabel i))) aeadKeys j
        let effSalts := Game.hybridFamily
          (fun i => S.toSalt (S.expand (prks i) (S.saltLabel i))) salts j
        ProbComp.eval (sframeMuRealRunWith S effKeys effSalts A)

private theorem cpaExtractHybrid_u_eq_cpaExpandHybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaExtractHybrid S A u = cpaExpandHybrid S A 0 := by
  simp only [cpaExtractHybrid, cpaExpandHybrid, Game.hybridFamily_self, Game.hybridFamily_zero,
    PMF.bind_const]

private theorem eval_real_sframeMuCpaToExpand [DecidableEq CTR] [DecidableEq ExpandLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype KeyOut] [Nonempty KeyOut]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {samplePRK : ProbComp PRK} {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin u) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (PRF.prfExperiment samplePRK S.expand
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A) false) =
      cpaExpandHybrid S A j.val := by
  simp only [PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, sframeMuCpaToExpand,
    cpaExpandHybrid, ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin, hPRK, hKey, hSalt,
    PMF.pi_uniformOfFintype]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with prkJ prks aeadKeys salts
  have he1 := Game.hybridFamily_step_real j prkJ prks aeadKeys
    (fun i p => S.toAeadKey (S.expand p (S.keyLabel i)))
  have he2 := Game.hybridFamily_step_real j prkJ prks salts
    (fun i p => S.toSalt (S.expand p (S.saltLabel i)))
  simp only [he1, he2]

private theorem eval_ideal_sframeMuCpaToExpand [DecidableEq CTR] [DecidableEq ExpandLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype KeyOut] [Nonempty KeyOut]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (j : Fin u) (hLabelNe : S.keyLabel j ≠ S.saltLabel j)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    {samplePRK : ProbComp PRK} {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (A : MuIndDollarAdversary u CTR AAD PT CT) :
    ProbComp.eval (PRF.prfExperiment samplePRK S.expand
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A) true) =
      cpaExpandHybrid S A (j.val + 1) := by
  have hbeq : (S.saltLabel j == S.keyLabel j) = false := beq_eq_false_iff_ne.mpr hLabelNe.symm
  simp only [PRF.prfExperiment, ↓reduceIte, sframeMuCpaToExpand, cpaExpandHybrid,
    ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbComp.eval_replicateFin, hPRK,
    hKey, hSalt, PMF.pi_uniformOfFintype, memoize, List.lookup_nil,
    List.lookup_cons, hbeq, ProbComp.eval_uniform, pmf_norm, PMF.map_id']
  conv_rhs =>
    enter [2, prks]
    rw [PMF.bind_uniformOfFintype_update j]
    enter [2, k, 2, aeadKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  conv_rhs =>
    simp only [PMF.bind_comm (PMF.uniformOfFintype (Fin u → _)) (PMF.uniformOfFintype AEADKey),
      PMF.bind_comm (PMF.uniformOfFintype (Fin u → _)) (PMF.uniformOfFintype Salt)]
    enter [2, k]
    rw [← PMF.bind_uniformOfFintype_comp hToSalt]
  conv_rhs =>
    rw [← PMF.bind_uniformOfFintype_comp hToKey]
  pmf_swap with kOut sOut prks aeadKeys salts
  have he1 := Game.hybridFamily_step_ideal j (S.toAeadKey kOut) aeadKeys
    (fun i => S.toAeadKey (S.expand (prks i) (S.keyLabel i)))
  have he2 := Game.hybridFamily_step_ideal j (S.toSalt sOut) salts
    (fun i => S.toSalt (S.expand (prks i) (S.saltLabel i)))
  simp only [he1, he2]

private def aeadHybridOracle [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) (sampleCt : PT → ProbComp CT)
    (j : ℕ) (q : MuEncQuery u CTR AAD PT) :
    StateT (MuCpaState u CTR) ProbComp (Option CT)
  | st =>
    if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then
      if q.user.val < j then do
        let ct ← sampleCt q.pt
        return (some ct, ⟨true, (q.user, q.ctr) :: st.seen⟩)
      else
        let nonce := S.deriveNonce (salts q.user) q.ctr
        pure (some (S.baseAead.encrypt (aeadKeys q.user) q.pt q.aad nonce),
          ⟨true, (q.user, q.ctr) :: st.seen⟩)
    else
      pure (none, ⟨false, st.seen⟩)

/-- `j`-th base-AEAD hybrid game for multi-user SFrame `mu-IND$-CPA`. -/
noncomputable def cpaAeadHybrid [DecidableEq CTR]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → AEADKey)).bind fun aeadKeys =>
    (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
      ProbComp.eval do
        let (guess, st) ← (A.runState (aeadHybridOracle S aeadKeys salts sampleCt j)).run ⟨true, []⟩
        return (st.ok && guess)

/-- At `j = 0`, `cpaAeadHybrid` equals the post-KDF real-encryption experiment. -/
theorem cpaAeadHybrid_zero_eq [DecidableEq CTR]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaAeadHybrid S sampleCt A 0 =
      (PMF.uniformOfFintype (Fin u → AEADKey)).bind fun aeadKeys =>
        (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
          ProbComp.eval (sframeMuRealRunWith S aeadKeys salts A) := by
  have hor (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) :
      aeadHybridOracle S aeadKeys salts sampleCt 0 = sframeMuRealOracle S aeadKeys salts := by
    funext q st
    simp [aeadHybridOracle, sframeMuRealOracle]
  simp only [cpaAeadHybrid, sframeMuRealRunWith, hor]

private theorem cpaExpandHybrid_u_eq_cpaAeadHybrid_zero [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaExpandHybrid S A u = cpaAeadHybrid S sampleCt A 0 := by
  rw [cpaAeadHybrid_zero_eq]
  simp only [cpaExpandHybrid, Game.hybridFamily_self, PMF.bind_const]

/-- At `j = u`, `cpaAeadHybrid` equals the ideal multi-user `mu-IND$-CPA` game. -/
theorem cpaAeadHybrid_u_eq_ideal [DecidableEq CTR]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : MuIndDollarAdversary u CTR AAD PT CT) :
    cpaAeadHybrid S sampleCt A u = ProbComp.eval (sframeMuIndDollarIdeal S sampleCt A) := by
  have hor (aeadKeys : Fin u → AEADKey) (salts : Fin u → Salt) :
      aeadHybridOracle S aeadKeys salts sampleCt u = fun q st =>
        if st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen) then do
          let ct ← sampleCt q.pt
          return (some ct, ⟨true, (q.user, q.ctr) :: st.seen⟩)
        else
          pure (none, ⟨false, st.seen⟩) := by
    funext q st
    simp [aeadHybridOracle]
  simp only [cpaAeadHybrid, sframeMuIndDollarIdeal, hor, PMF.bind_const]

private theorem nonce_not_mem_filter_map
    {deriveNonce : Salt → CTR → Nonce} {validCtr : Set CTR}
    (hNonceInj : ∀ s : Salt, Set.InjOn (deriveNonce s) validCtr)
    (salt : Salt) (j : Fin u) (ctr : CTR) (hctr : ctr ∈ validCtr)
    (seen : List (Fin u × CTR)) (hseen : ∀ p ∈ seen, p.2 ∈ validCtr)
    (hfresh : (j, ctr) ∉ seen) :
    deriveNonce salt ctr ∉
      (seen.filter fun p => decide (p.1 = j)).map (fun p => deriveNonce salt p.2) := by
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨i, c⟩, hfilt, heq⟩
  rw [List.mem_filter] at hfilt
  have hi : i = j := of_decide_eq_true hfilt.2
  have hc : c = ctr := hNonceInj salt (hseen (i, c) hfilt.1) hctr heq
  subst hi
  subst hc
  exact hfresh hfilt.1

private theorem runWith_sframeMuCpaBaseHandler_eq [DecidableEq CTR]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {validCtr : Set CTR}
    (aeadKeys aeadKeys' : Fin u → AEADKey) (salts : Fin u → Salt) (sampleCt : PT → ProbComp CT)
    (j : Fin u) (k : ℕ)
    (oExt : NonceCipher.EncQuery PT AAD Nonce → StateT (BaseCpaState Nonce) ProbComp (Option CT))
    (hStep : ∀ q st, q.ctr ∈ validCtr → (∀ p ∈ st.seen, p.2 ∈ validCtr) →
      let extSeen := fun s : MuCpaState u CTR =>
        (s.seen.filter fun p => decide (p.1 = j)).map fun p => S.deriveNonce (salts j) p.2
      let liftSt := fun s : MuCpaState u CTR => (s, (⟨true, extSeen s⟩ : BaseCpaState Nonce))
      (ProbComp.eval (aeadHybridOracle S aeadKeys' salts sampleCt k q st)).map
          (Prod.map id liftSt) =
        (ProbOracleComp.runWith (fun q' s' => ProbComp.eval (oExt q' s'))
          ((sframeMuCpaBaseHandler S aeadKeys salts sampleCt j q).run st) ⟨true, extSeen st⟩).map
          (fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂)))
    {A : MuIndDollarAdversary u CTR AAD PT CT}
    (hCtr : A.QueriesSatisfy fun q => q.ctr ∈ validCtr) :
    (ProbOracleComp.runWith (fun q st => ProbComp.eval (oExt q st))
        ((ProbOracleComp.simulateState
          (sframeMuCpaBaseHandler S aeadKeys salts sampleCt j) A).run ⟨true, []⟩)
        ⟨true, []⟩).bind (fun p => PMF.pure (p.2.ok && (p.1.2.ok && p.1.1))) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval (aeadHybridOracle S aeadKeys' salts sampleCt k q st))
        A ⟨true, []⟩).bind (fun p => PMF.pure (p.2.ok && p.1)) := by
  let extSeen (st : MuCpaState u CTR) : List Nonce :=
    (st.seen.filter fun p => decide (p.1 = j)).map fun p => S.deriveNonce (salts j) p.2
  let liftSt (st : MuCpaState u CTR) : MuCpaState u CTR × BaseCpaState Nonce :=
    (st, ⟨true, extSeen st⟩)
  let inv (st : MuCpaState u CTR) : Prop := ∀ p ∈ st.seen, p.2 ∈ validCtr
  have hpres : ∀ q st, q.ctr ∈ validCtr → inv st → ∀ a st',
      (a, st') ∈ (ProbComp.eval (aeadHybridOracle S aeadKeys' salts sampleCt k q st)).support →
      inv st' := by
    intro q st hq hst a st' hmem
    simp only [aeadHybridOracle] at hmem
    split_ifs at hmem <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    · rcases hmem with ⟨_, _, _, rfl⟩
      exact fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hq) (hst p)
    · rcases hmem with ⟨_, rfl⟩
      exact fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hq) (hst p)
    · exact hmem.2 ▸ hst
  have hsim := ProbOracleComp.runWith_simulation_of_queries
    (fun q st => ProbComp.eval (aeadHybridOracle S aeadKeys' salts sampleCt k q st))
    (fun q st => (ProbOracleComp.runWith (fun q' s' => ProbComp.eval (oExt q' s'))
      ((sframeMuCpaBaseHandler S aeadKeys salts sampleCt j q).run st.1) st.2).map
      fun ⟨⟨a, s₁⟩, s₂⟩ => (a, s₁, s₂))
    (fun st => PMF.pure (liftSt st)) (fun q => q.ctr ∈ validCtr) inv hpres
    (fun q st hq hst => by
      simpa only [PMF.pure_bind, PMF.pure_map, PMF.map, Prod.map, id_eq, Function.comp_def,
        liftSt, extSeen] using hStep q st hq hst)
    A ⟨true, []⟩ hCtr (by simp [inv])
  rw [PMF.pure_bind] at hsim
  rw [ProbOracleComp.runWith_simulateState, PMF.bind_map]
  have hfin := congrArg (PMF.map fun p => p.2.2.ok && (p.2.1.ok && p.1)) hsim
  simpa only [PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.bind_bind, Function.comp_def, liftSt,
    extSeen, List.filter_nil, List.map_nil, Bool.true_and, PMF.map] using hfin.symm

/-- Against `baseIndDollarReal`, `sframeMuCpaToBaseAead j A` evaluates to `cpaAeadHybrid j`. -/
theorem eval_real_sframeMuCpaToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {validCtr : Set CTR}
    (hNonceInj : ∀ s : Salt, Set.InjOn (S.deriveNonce s) validCtr)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u) {A : MuIndDollarAdversary u CTR AAD PT CT}
    (hCtr : A.QueriesSatisfy fun q => q.ctr ∈ validCtr) :
    ProbComp.eval (baseIndDollarReal S.baseAead sampleAeadKey S.validMsg
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A)) =
      cpaAeadHybrid S sampleCt A j.val := by
  simp only [baseIndDollarReal, sframeMuCpaToBaseAead, cpaAeadHybrid, hKey,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_replicateFin, hSalt, PMF.pi_uniformOfFintype,
    pmf_norm]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with k aeadKeys salts
  refine runWith_sframeMuCpaBaseHandler_eq S aeadKeys (Function.update aeadKeys j k) salts sampleCt
    j j.val _ (fun q st hq hseen => ?_) hCtr
  simp only [aeadHybridOracle, StateT.run, sframeMuCpaBaseHandler]
  by_cases hadm : st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen)
  · simp only [hadm, ↓reduceIte]
    have hvalid : S.validMsg q.pt = true := by
      cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
    have hfresh : (q.user, q.ctr) ∉ st.seen := of_decide_eq_true <| by
      cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
    by_cases hlt : q.user.val < j.val
    · have hne : q.user ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      simp [hlt, hne, pmf_norm, ProbOracleComp.runWith_sample]
    · by_cases heq : q.user = j
      · subst heq
        have hnf := nonce_not_mem_filter_map hNonceInj (salts q.user) q.user q.ctr hq st.seen hseen
          hfresh
        simp [hvalid, hnf, pmf_norm, ProbOracleComp.runWith_query]
      · simp [hlt, heq, pmf_norm, ProbOracleComp.runWith_pure]
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte]
    simp [pmf_norm, ProbOracleComp.runWith_pure]

/-- Against `baseIndDollarIdeal`, `sframeMuCpaToBaseAead j A` evaluates to `cpaAeadHybrid (j+1)`. -/
theorem eval_ideal_sframeMuCpaToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {validCtr : Set CTR}
    (hNonceInj : ∀ s : Salt, Set.InjOn (S.deriveNonce s) validCtr)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin u) {A : MuIndDollarAdversary u CTR AAD PT CT}
    (hCtr : A.QueriesSatisfy fun q => q.ctr ∈ validCtr) :
    ProbComp.eval (baseIndDollarIdeal sampleCt S.validMsg
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A)) =
      cpaAeadHybrid S sampleCt A (j.val + 1) := by
  simp only [baseIndDollarIdeal, sframeMuCpaToBaseAead, cpaAeadHybrid,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_replicateFin, hKey, hSalt, PMF.pi_uniformOfFintype,
    pmf_norm]
  refine congrArg (PMF.bind _) (funext fun aeadKeys =>
    congrArg (PMF.bind _) (funext fun salts => ?_))
  refine runWith_sframeMuCpaBaseHandler_eq S aeadKeys aeadKeys salts sampleCt j (j.val + 1) _
    (fun q st hq hseen => ?_) hCtr
  simp only [aeadHybridOracle, StateT.run, sframeMuCpaBaseHandler]
  by_cases hadm : st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen)
  · simp only [hadm, ↓reduceIte]
    have hvalid : S.validMsg q.pt = true := by
      cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
    have hfresh : (q.user, q.ctr) ∉ st.seen := of_decide_eq_true <| by
      cases h1 : st.ok <;> cases h2 : S.validMsg q.pt <;> simp_all
    by_cases hlt : q.user.val < j.val
    · have hne : q.user ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      have hlt' : q.user.val < j.val + 1 := by omega
      simp [hlt, hlt', hne, pmf_norm, ProbOracleComp.runWith_sample]
    · by_cases heq : q.user = j
      · subst heq
        have hnf := nonce_not_mem_filter_map hNonceInj (salts q.user) q.user q.ctr hq st.seen hseen
          hfresh
        simp [hvalid, hnf, pmf_norm, ProbOracleComp.runWith_query]
      · have hgt : ¬ q.user.val < j.val + 1 := by
          have hne : q.user.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, hgt, pmf_norm, ProbOracleComp.runWith_pure]
  · simp only [hadm, Bool.false_eq_true, ↓reduceIte]
    simp [pmf_norm, ProbOracleComp.runWith_pure]

/-- **Multi-User SFrame `mu-IND$-CPA` Confidentiality Reduction**:
under unique `(KID, CTR)` pairs, domain-separated key/salt labels `S.keyLabel j ≠ S.saltLabel j`,
uniform-preserving `S.toAeadKey` / `S.toSalt`, and salt-XOR nonce derivation injective (`Set.InjOn`)
on an admissible counter domain `validCtr`, the multi-user `mu-IND$-CPA` distinguishing advantage of
any adversary `A` querying counters in `validCtr` against RFC 9605 SFrame is bounded by:
`∑ j : Fin u, PRF.prfAdvantage sampleBaseKey S.extract (sframeMuCpaToExtract ... j A) +`
`∑ j : Fin u, PRF.prfAdvantage samplePRK S.expand (sframeMuCpaToExpand ... j A) +`
`∑ j : Fin u, baseIndDollarAdv S.baseAead sampleAeadKey sampleCt S.validMsg`
`  (sframeMuCpaToBaseAead ... j A)`. -/
theorem advantage_sframeMuIndDollar_le [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hLabelNe : ∀ j : Fin u, S.keyLabel j ≠ S.saltLabel j)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    {validCtr : Set CTR}
    (hNonceInj : ∀ s : Salt, Set.InjOn (S.deriveNonce s) validCtr)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) {A : MuIndDollarAdversary u CTR AAD PT CT}
    (hCtr : A.QueriesSatisfy fun q => q.ctr ∈ validCtr) :
    Game.advantage
        (ProbComp.eval (sframeMuIndDollarReal S sampleBaseKey A))
        (ProbComp.eval (sframeMuIndDollarIdeal S sampleCt A)) ≤
      (∑ j : Fin u, PRF.prfAdvantage sampleBaseKey S.extract
        (sframeMuCpaToExtract S sampleBaseKey samplePRK j A)) +
      (∑ j : Fin u, PRF.prfAdvantage samplePRK S.expand
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A)) +
      (∑ j : Fin u, baseIndDollarAdv S.baseAead sampleAeadKey sampleCt S.validMsg
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A)) := by
  have h1 : Game.advantage (cpaExtractHybrid S A 0) (cpaExtractHybrid S A u) ≤
      ∑ j : Fin u, PRF.prfAdvantage sampleBaseKey S.extract
        (sframeMuCpaToExtract S sampleBaseKey samplePRK j A) := by
    hybrid_step
    intro j
    dsimp only [PRF.prfAdvantage, Experiment.advantage]
    rw [eval_real_sframeMuCpaToExtract S hBase hPRK j A,
      eval_ideal_sframeMuCpaToExtract S hBase hPRK j A]
  have h2 : Game.advantage (cpaExpandHybrid S A 0) (cpaExpandHybrid S A u) ≤
      ∑ j : Fin u, PRF.prfAdvantage samplePRK S.expand
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j A) := by
    hybrid_step
    intro j
    dsimp only [PRF.prfAdvantage, Experiment.advantage]
    rw [eval_real_sframeMuCpaToExpand S hPRK hKey hSalt j A,
      eval_ideal_sframeMuCpaToExpand S j (hLabelNe j) hToKey hToSalt hPRK hKey hSalt A]
  have h3 : Game.advantage (cpaAeadHybrid S sampleCt A 0) (cpaAeadHybrid S sampleCt A u) ≤
      ∑ j : Fin u, baseIndDollarAdv S.baseAead sampleAeadKey sampleCt S.validMsg
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j A) := by
    hybrid_step
    intro j
    rw [baseIndDollarAdv, eval_real_sframeMuCpaToBaseAead S hNonceInj hKey hSalt sampleCt j hCtr,
      eval_ideal_sframeMuCpaToBaseAead S hNonceInj hKey hSalt sampleCt j hCtr]
  rw [eval_sframeMuIndDollarReal_eq_hybrid_zero S hBase A, ← cpaAeadHybrid_u_eq_ideal S sampleCt A]
  rw [cpaExtractHybrid_u_eq_cpaExpandHybrid_zero S A] at h1
  rw [cpaExpandHybrid_u_eq_cpaAeadHybrid_zero S sampleCt A] at h2
  game_trans [cpaExpandHybrid S A 0, cpaAeadHybrid S sampleCt A 0] using [h1, h2, h3]

/-! ### Positive and negative boundary witnesses -/

/-- Positive witness: `advantage_sframeMuIndDollar_le` instantiates non-vacuously with unbounded
`CTR = ℕ`, fixed-width `Nonce = BitVec 96`, and `List UInt8` HKDF labels and AAD over the RFC 9605
counter range `validCtr = {c | c < 2 ^ 64}`. -/
private example :
    let S : SFrameAeadScheme 1 (BitVec 8) (List UInt8) (BitVec 8) (List UInt8) (BitVec 8)
        (BitVec 8) (BitVec 8) ℕ (BitVec 96) (List UInt8) (BitVec 8) (BitVec 8) :=
      { extract := fun k _ => k
        extractLabel := [0]
        expand := fun prk _ => prk
        keyLabel := fun _ => [1]
        saltLabel := fun _ => [2]
        toAeadKey := id
        toSalt := id
        deriveNonce := fun s ctr => BitVec.zeroExtend 96 s ^^^ BitVec.ofNat 96 ctr
        baseAead :=
          { encrypt := fun k m _ n => m ^^^ k ^^^ n.truncate 8
            decrypt := fun k c _ n => some (c ^^^ n.truncate 8 ^^^ k) }
        validMsg := fun _ => true }
    let A : ProbOracleComp
        (fun _ : MuEncQuery 1 ℕ (List UInt8) (BitVec 8) => Option (BitVec 8)) Bool := do
      let _ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ (List UInt8) (BitVec 8) => Option (BitVec 8))
        ⟨0, 0, [1], 0#8⟩
      let _ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ (List UInt8) (BitVec 8) => Option (BitVec 8))
        ⟨0, 1, [2], 1#8⟩
      pure true
    Game.advantage
        (ProbComp.eval (sframeMuIndDollarReal S (ProbComp.uniform (BitVec 8)) A))
        (ProbComp.eval (sframeMuIndDollarIdeal S (fun _ => ProbComp.uniform (BitVec 8)) A)) ≤
      (∑ j : Fin 1, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) S.extract
        (sframeMuCpaToExtract S (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8)) j A)) +
      (∑ j : Fin 1, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) S.expand
        (sframeMuCpaToExpand S (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j A)) +
      (∑ j : Fin 1, baseIndDollarAdv S.baseAead (ProbComp.uniform (BitVec 8))
        (fun _ => ProbComp.uniform (BitVec 8)) S.validMsg
        (sframeMuCpaToBaseAead S (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (fun _ => ProbComp.uniform (BitVec 8)) j A)) := by
  intro S A
  have hInj : ∀ s : BitVec 8, Set.InjOn (S.deriveNonce s) {c : ℕ | c < 2 ^ 64} := by
    intro s c₁ hc₁ c₂ hc₂ h
    have hx := congrArg (BitVec.zeroExtend 96 s ^^^ ·) h
    simp only [S, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hx
    have hn := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_ofNat] at hn
    simp only [Set.mem_ofPred_eq] at hc₁ hc₂
    omega
  have hCtr : A.QueriesSatisfy fun q => q.ctr ∈ {c : ℕ | c < 2 ^ 64} :=
    OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by norm_num, fun _ =>
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by norm_num, fun _ =>
        OracleComp.QueriesSatisfy.pure _⟩⟩
  exact advantage_sframeMuIndDollar_le S (fun _ => by dsimp [S]; decide)
    (by simp [S, PMF.map_id]) (by simp [S, PMF.map_id]) hInj
    (ProbComp.eval_uniform _) (ProbComp.eval_uniform _) (ProbComp.eval_uniform _)
    (ProbComp.eval_uniform _) (fun _ => ProbComp.uniform (BitVec 8)) hCtr

/-- Negative boundary witness: querying colliding counters (`0` and `256` under an 8-bit nonce)
violates the counter-domain restriction and yields distinguishing advantage `1 / 2` in
`sframeMuIndDollarReal` vs `sframeMuIndDollarIdeal` even though all `(user, ctr)` pairs are
distinct. -/
private example :
    let S : SFrameAeadScheme 1 (BitVec 8) (List UInt8) (BitVec 8) (List UInt8) (BitVec 8)
        (BitVec 8) (BitVec 8) ℕ (BitVec 8) Unit Bool Bool :=
      { extract := fun k _ => k
        extractLabel := [0]
        expand := fun prk _ => prk
        keyLabel := fun _ => [1]
        saltLabel := fun _ => [2]
        toAeadKey := id
        toSalt := id
        deriveNonce := fun s ctr => s ^^^ BitVec.ofNat 8 ctr
        baseAead :=
          { encrypt := fun k m _ n => xor m (BitVec.getLsbD (k ^^^ n) 0)
            decrypt := fun k c _ n => some (xor c (BitVec.getLsbD (k ^^^ n) 0)) }
        validMsg := fun _ => true }
    let A : ProbOracleComp (fun _ : MuEncQuery 1 ℕ Unit Bool => Option Bool) Bool := do
      let c₁ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ Unit Bool => Option Bool) ⟨0, 0, (), false⟩
      let c₂ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ Unit Bool => Option Bool) ⟨0, 256, (), false⟩
      pure (decide (c₁ = c₂))
    Game.advantage
        (ProbComp.eval (sframeMuIndDollarReal S (ProbComp.uniform (BitVec 8)) A))
        (ProbComp.eval (sframeMuIndDollarIdeal S (fun _ => ProbComp.uniform Bool) A)) =
      1 / 2 := by
  intro S A
  have hwrap : BitVec.ofNat 8 256 = BitVec.ofNat 8 0 := by decide
  have hReal : ProbComp.eval (sframeMuIndDollarReal S (ProbComp.uniform (BitVec 8)) A) =
      PMF.pure true := by
    simp only [sframeMuIndDollarReal, sframeMuRealRunWith, A, ProbComp.eval_bind,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbComp.eval_pure]
    simp [sframeMuRealOracle, S, hwrap, PMF.bind_const]
  have hIdealBind : ProbComp.eval (sframeMuIndDollarIdeal S (fun _ => ProbComp.uniform Bool) A) =
      (PMF.uniformOfFintype Bool).bind fun c₁ =>
        (PMF.uniformOfFintype Bool).bind fun c₂ => PMF.pure (decide (c₁ = c₂)) := by
    simp only [sframeMuIndDollarIdeal, A, ProbComp.eval_bind, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbComp.eval_pure]
    simp [S, PMF.map]
  have hIdeal : ProbComp.eval (sframeMuIndDollarIdeal S (fun _ => ProbComp.uniform Bool) A) =
      PMF.uniformOfFintype Bool := by
    rw [hIdealBind]
    ext b
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_bool,
      Nat.cast_ofNat, tsum_bool]
    cases b <;> simp [← mul_add, ENNReal.inv_two_add_inv_two]
  rw [hReal, hIdeal, Game.advantage_pure_true_left]
  simp [Game.failProbability, ENNReal.toNNReal_ofNat]

end MultiUserConfidentiality

end Cslib.Crypto.Protocols.SFrame
