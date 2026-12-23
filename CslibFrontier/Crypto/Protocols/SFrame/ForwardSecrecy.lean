/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SFrame.Confidentiality
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.PMFSwap

/-!
# Forward Secrecy of RFC 9605 SFrame Epoch/KID Key Ratcheting

This module formalizes forward secrecy for RFC 9605 Section 5.1 symmetric epoch/KID key
ratcheting: starting from an initial uniform base key `base_key_0`, each epoch `e ∈ {0, …, E - 1}`
derives its per-epoch pseudorandom key `prk_e = extract base_key_e extractLabel`, its encryption
key `aead_key_e = toAeadKey (expand prk_e (keyLabel e))`, its salt
`salt_e = toSalt (expand prk_e (saltLabel e))`, and the next epoch's base key
`base_key_{e + 1} = toNextBaseKey (expand prk_e ratchetLabel)` using pairwise distinct domain
labels (`keyLabel e`, `saltLabel e`, `ratchetLabel`, verified for RFC 9605 in `Spec.lean` via
`sframeKeyLabel_ne_sframeSaltLabel`, `sframeKeyLabel_ne_sframeRatchetLabel`, and
`sframeSaltLabel_ne_sframeRatchetLabel`).

## Security model and scope

* **Post-compromise epoch-ratchet forward-secrecy game (`sframeRatchetFSReal`,
  `sframeRatchetFSIdeal`):** Models an adversary `A : BaseKey → MuIndDollarAdversary E CTR AAD PT
  CT` that **receives the compromised post-ratchet base key `base_key_E` as explicit input** (which
  suffices to derive all keys for epochs `≥ E`) and adaptively queries encryption across all past
  epochs `e : Fin E` under unique `(epoch, ctr)` pairs.
  - In `sframeRatchetFSReal`, `base_key_E` is the real `E`-times-ratcheted key from `base_key_0`,
    and past epochs `0, …, E - 1` encrypt with the real ratcheted `(aead_key_e, salt_e)`.
  - In `sframeRatchetFSIdeal`, `base_key_E` is an independent fresh uniform `BaseKey`, and all
    past-epoch ciphertexts are replaced by independent draws from `sampleCt`.
* **`E`-step chain-decoupling hybrid:** At epoch `j : Fin E`, replacing `extract base_key_j` with a
  uniform `prk_j` (`1`-query Extract PRF reduction `sframeRatchetToExtract`) and then replacing
  `expand prk_j` at the three pairwise distinct labels `(keyLabel j, saltLabel j, ratchetLabel)`
  with independent uniform `(aead_key_j, salt_j, base_key_{j + 1})` (`3`-query Expand PRF reduction
  `sframeRatchetToExpand`) decouples epoch `j` from the downstream chain `(j + 1, …, E)` and from
  the compromised key `base_key_E`. After `E` steps, all past-epoch keys and `base_key_E` are
  jointly independent and uniform, and `sframeRatchetToBaseAead` reduces the remaining `E` epochs
  to single-user `baseIndDollarAdv` (`NonceCipher` `IND$-CPA`).
* **Fair-coin sampler parameterization:** All three explicit reductions (`sframeRatchetToExtract`,
  `sframeRatchetToExpand`, `sframeRatchetToBaseAead`) take explicit `ProbComp` samplers for direct
  strict oracle-PPT certification in
  `CslibFrontier.Crypto.Protocols.SFrame.PolyTime.Confidentiality`.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.SFrameRatchetScheme`: extends `SFrameAeadScheme` with
  `ratchetLabel` and `toNextBaseKey`.
* `Cslib.Crypto.Protocols.SFrame.ratchetStep`, `Cslib.Crypto.Protocols.SFrame.ratchetFrom`:
  deterministic single-step and iterated base-key ratchet chain.
* `Cslib.Crypto.Protocols.SFrame.sframeRatchetFSReal`,
  `Cslib.Crypto.Protocols.SFrame.sframeRatchetFSIdeal`: epoch-ratchet forward-secrecy games.
* `Cslib.Crypto.Protocols.SFrame.sframeRatchetToExtract`,
  `Cslib.Crypto.Protocols.SFrame.sframeRatchetToExpand`,
  `Cslib.Crypto.Protocols.SFrame.sframeRatchetToBaseAead`: explicit per-epoch hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.SFrame.ratchetFrom_self`,
  `Cslib.Crypto.Protocols.SFrame.ratchetFrom_succ`: exact base and step equations for the ratchet
  chain.
* `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeRatchetToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeRatchetToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_sframeRatchetToBaseAead`: exact query bounds (`1`,
  `3`, and `q`).
* `Cslib.Crypto.Protocols.SFrame.advantage_sframeRatchetFS_le`: concrete forward-secrecy bound
  `∑ j, Adv_Extract + ∑ j, Adv_Expand + ∑ j, Adv_{IND$-CPA}(baseAead)`.

## References

* E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
  Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024, Sections
  4.4.2 and 5.1 (primary text verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## 1. Epoch-Ratchet SFrame Scheme and Forward-Secrecy Games -/

/-- RFC 9605 Section 5.1 epoch-ratcheting SFrame scheme over `E` epochs, extending
`SFrameAeadScheme` with the ratchet domain label `"SFrame 1.0 Ratchet"` and next-base-key
projection `toNextBaseKey`. -/
structure SFrameRatchetScheme (E : ℕ)
    (BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type) where
  /-- Underlying `E`-epoch SFrame AEAD scheme (extract, expand, per-epoch key/salt labels,
  salt-XOR nonce, and base `NonceCipher`). -/
  aead : SFrameAeadScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
    AAD PT CT
  /-- Ratchet expansion label (RFC 9605 Section 5.1 `"SFrame 1.0 Ratchet"`). -/
  ratchetLabel : ExpandLabel
  /-- Extract the next epoch's `BaseKey` from expanded ratchet output. -/
  toNextBaseKey : KeyOut → BaseKey

section RatchetForwardSecrecy

variable {E : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

/-- Single RFC 9605 Section 5.1 key-ratchet step
`base_key_{e+1} = toNextBaseKey (expand (extract base_key_e extractLabel) ratchetLabel)`. -/
@[expose] def ratchetStep
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (bk : BaseKey) : BaseKey :=
  S.toNextBaseKey (S.aead.expand (S.aead.extract bk S.aead.extractLabel) S.ratchetLabel)

/-- Base key at epoch `i` obtained by starting from `bk` at epoch `k` and applying `ratchetStep`
`i - k` times. -/
@[expose] def ratchetFrom
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (k : ℕ) (bk : BaseKey) (i : ℕ) : BaseKey :=
  (ratchetStep S)^[i - k] bk

/-- Starting a ratchet chain at epoch `k` with `bk` leaves epoch `k` equal to `bk`. -/
@[simp, scoped grind =]
theorem ratchetFrom_self
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (k : ℕ) (bk : BaseKey) :
    ratchetFrom S k bk k = bk := by
  simp [ratchetFrom]

/-- Advancing a ratchet chain one step from `k` to `k + 1` replaces `bk` by `ratchetStep S bk` for
every epoch `i > k`. -/
theorem ratchetFrom_succ
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {k i : ℕ} (hki : k < i) (bk : BaseKey) :
    ratchetFrom S k bk i = ratchetFrom S (k + 1) (ratchetStep S bk) i := by
  have hsub : i - k = (i - (k + 1)) + 1 := by omega
  simp only [ratchetFrom, hsub, Function.iterate_succ_apply]

/-- Derive an epoch's `(aeadKey, salt)` from its base key `bk` and epoch index `i : Fin E`. -/
@[expose] def epochAeadKey
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (i : Fin E) (bk : BaseKey) : AEADKey :=
  S.aead.toAeadKey (S.aead.expand (S.aead.extract bk S.aead.extractLabel) (S.aead.keyLabel i))

/-- Derive an epoch's salt from its base key `bk` and epoch index `i : Fin E`. -/
@[expose] def epochSalt
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (i : Fin E) (bk : BaseKey) : Salt :=
  S.aead.toSalt (S.aead.expand (S.aead.extract bk S.aead.extractLabel) (S.aead.saltLabel i))

/-- **Real-world RFC 9605 epoch-ratchet forward-secrecy game**:
samples initial `base_key_0 ← sampleBaseKey`, derives all past-epoch keys `0, …, E - 1` along the
ratchet chain together with the **compromised post-ratchet base key `base_key_E`**, gives
`base_key_E` to `A`, and answers `A`'s adaptive encryption queries across epochs `0, …, E - 1`. -/
@[expose] def sframeRatchetFSReal [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) : ProbComp Bool := do
  let baseKey₀ ← sampleBaseKey
  let aeadKeys : Fin E → AEADKey := fun i => epochAeadKey S i (ratchetFrom S 0 baseKey₀ i.val)
  let salts : Fin E → Salt := fun i => epochSalt S i (ratchetFrom S 0 baseKey₀ i.val)
  let compromisedBaseKey : BaseKey := ratchetFrom S 0 baseKey₀ E
  sframeMuRealRunWith S.aead aeadKeys salts (A compromisedBaseKey)

/-- **Ideal-world RFC 9605 epoch-ratchet forward-secrecy game**:
gives `A` an independent fresh uniform `compromisedBaseKey ← sampleBaseKey` and answers every
admissible unique-`(epoch, ctr)` past-epoch query with a fresh ciphertext from `sampleCt`. -/
@[expose] def sframeRatchetFSIdeal [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (sampleCt : PT → ProbComp CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) : ProbComp Bool := do
  let compromisedBaseKey ← sampleBaseKey
  sframeMuIndDollarIdeal S.aead sampleCt (A compromisedBaseKey)

/-! ## 3. Explicit Fair-Coin-Compatible Per-Epoch Hybrid Reductions -/

/-- **Epoch-`j` `Extract` PRF reduction**: replaces epoch `j`'s `extract base_key_j extractLabel`
with `1` external `Extract` PRF query, sampling independent `(aeadKey, salt)` for epochs `< j`,
expanding epoch `j`'s key/salt/next-base-key from the returned `prkJ`, and continuing the real
ratchet chain from epoch `j + 1` up to the compromised key `base_key_E`. -/
@[expose] def sframeRatchetToExtract [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExtractLabel => PRK) Bool := do
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin E sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin E sampleSalt)
  let prkJ ← ProbOracleComp.query (spec := fun _ : ExtractLabel => PRK) S.aead.extractLabel
  let nextBase := S.toNextBaseKey (S.aead.expand prkJ S.ratchetLabel)
  let effKeys : Fin E → AEADKey := fun i =>
    if i.val < j.val then aeadKeys i
    else if i = j then S.aead.toAeadKey (S.aead.expand prkJ (S.aead.keyLabel j))
    else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let effSalts : Fin E → Salt := fun i =>
    if i.val < j.val then salts i
    else if i = j then S.aead.toSalt (S.aead.expand prkJ (S.aead.saltLabel j))
    else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let finalBase := ratchetFrom S (j.val + 1) nextBase E
  ProbOracleComp.sample (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

/-- `sframeRatchetToExtract` makes at most `1` external `Extract` PRF query. -/
theorem isQueryBounded_sframeRatchetToExtract [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    (sframeRatchetToExtract S sampleAeadKey sampleSalt j A).IsQueryBounded 1 := by
  unfold sframeRatchetToExtract
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query S.aead.extractLabel)
        fun _ => ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- **Epoch-`j` `Expand` PRF reduction**: replaces epoch `j`'s three `expand prk_j` evaluations
(`keyLabel j`, `saltLabel j`, `ratchetLabel`) with `3` external `Expand` PRF queries, continuing
the real ratchet chain from epoch `j + 1` up to `base_key_E`. -/
@[expose] def sframeRatchetToExpand [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbOracleComp (fun _ : ExpandLabel => KeyOut) Bool := do
  let aeadKeys ← ProbOracleComp.sample (OracleComp.replicateFin E sampleAeadKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin E sampleSalt)
  let kOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.aead.keyLabel j)
  let sOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.aead.saltLabel j)
  let rOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) S.ratchetLabel
  let nextBase := S.toNextBaseKey rOut
  let effKeys : Fin E → AEADKey := fun i =>
    if i.val < j.val then aeadKeys i
    else if i = j then S.aead.toAeadKey kOut
    else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let effSalts : Fin E → Salt := fun i =>
    if i.val < j.val then salts i
    else if i = j then S.aead.toSalt sOut
    else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)
  let finalBase := ratchetFrom S (j.val + 1) nextBase E
  ProbOracleComp.sample (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

/-- `sframeRatchetToExpand` makes at most `3` external `Expand` PRF queries. -/
theorem isQueryBounded_sframeRatchetToExpand [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleAeadKey : ProbComp AEADKey) (sampleSalt : ProbComp Salt) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    (sframeRatchetToExpand S sampleAeadKey sampleSalt j A).IsQueryBounded 3 := by
  unfold sframeRatchetToExpand
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query (S.aead.keyLabel j))
        fun _ => OracleComp.IsCostBounded.bind
          (ProbOracleComp.IsQueryBounded.query (S.aead.saltLabel j))
          fun _ => OracleComp.IsCostBounded.bind
            (ProbOracleComp.IsQueryBounded.query S.ratchetLabel) fun _ =>
              ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- **Epoch-`j` base-AEAD `IND$-CPA` reduction**: samples an independent compromised base key
`finalBase ← sampleBaseKey` and delegates epoch `j`'s encryptions to `sframeMuCpaToBaseAead`. -/
@[expose] def sframeRatchetToBaseAead [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (sampleAeadKey : ProbComp AEADKey)
    (sampleSalt : ProbComp Salt) (sampleCt : PT → ProbComp CT) (j : Fin E)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery PT AAD Nonce => Option CT) Bool := do
  let finalBase ← ProbOracleComp.sample sampleBaseKey
  sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (A finalBase)

/-- `sframeRatchetToBaseAead` preserves external query budgets `1:1`. -/
theorem isQueryBounded_sframeRatchetToBaseAead [DecidableEq CTR]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleBaseKey : ProbComp BaseKey) (sampleAeadKey : ProbComp AEADKey)
    (sampleSalt : ProbComp Salt) (sampleCt : PT → ProbComp CT) (j : Fin E)
    {A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT} {q : ℕ}
    (hQ : ∀ bk, (A bk).IsQueryBounded q) :
    (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A).IsQueryBounded
      q := by
  unfold sframeRatchetToBaseAead
  refine ProbOracleComp.isCostBounded_sample_bind fun bk =>
    isQueryBounded_sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (hQ bk)

/-! ## 4. Chain-Decoupling Hybrid Proofs and Main Forward-Secrecy Bound -/

private noncomputable def ratchetChainHybrid [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin E → AEADKey)).bind fun aeadKeys =>
    (PMF.uniformOfFintype (Fin E → Salt)).bind fun salts =>
      (PMF.uniformOfFintype BaseKey).bind fun curBase =>
        let effKeys := Game.hybridFamily
          (fun i => epochAeadKey S i (ratchetFrom S k curBase i.val)) aeadKeys k
        let effSalts := Game.hybridFamily
          (fun i => epochSalt S i (ratchetFrom S k curBase i.val)) salts k
        let finalBase := ratchetFrom S k curBase E
        ProbComp.eval (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

private noncomputable def ratchetMidHybrid [DecidableEq CTR]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) (j : Fin E) : Game :=
  (PMF.uniformOfFintype (Fin E → AEADKey)).bind fun aeadKeys =>
    (PMF.uniformOfFintype (Fin E → Salt)).bind fun salts =>
      (PMF.uniformOfFintype PRK).bind fun prkJ =>
        let nextBase := S.toNextBaseKey (S.aead.expand prkJ S.ratchetLabel)
        let effKeys : Fin E → AEADKey := fun i =>
          if i.val < j.val then aeadKeys i
          else if i = j then S.aead.toAeadKey (S.aead.expand prkJ (S.aead.keyLabel j))
          else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)
        let effSalts : Fin E → Salt := fun i =>
          if i.val < j.val then salts i
          else if i = j then S.aead.toSalt (S.aead.expand prkJ (S.aead.saltLabel j))
          else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)
        let finalBase := ratchetFrom S (j.val + 1) nextBase E
        ProbComp.eval (sframeMuRealRunWith S.aead effKeys effSalts (A finalBase))

private theorem eval_sframeRatchetFSReal_eq_chainHybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval (sframeRatchetFSReal S sampleBaseKey A) = ratchetChainHybrid S A 0 := by
  simp only [sframeRatchetFSReal, ratchetChainHybrid, Game.hybridFamily_zero, ProbComp.eval_bind,
    hBase, PMF.bind_const]

private theorem ratchet_extract_hybrid_eq {α : Type}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (j : Fin E) (curBase : BaseKey) (ideal : Fin E → α) (derive : Fin E → BaseKey → α) :
    (fun i : Fin E =>
      if i.val < j.val then ideal i
      else if i = j then derive j curBase
      else derive i (ratchetFrom S (j.val + 1) (ratchetStep S curBase) i.val)) =
    Game.hybridFamily (fun i => derive i (ratchetFrom S j.val curBase i.val)) ideal j.val := by
  funext i
  simp only [Game.hybridFamily]
  by_cases hlt : i.val < j.val
  · simp [hlt]
  · by_cases heq : i = j
    · subst heq
      simp
    · have hgt : j.val < i.val := by
        have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      simp [hlt, heq, ratchetFrom_succ S hgt curBase]

private theorem eval_real_sframeRatchetToExtract [DecidableEq CTR] [DecidableEq ExtractLabel]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin E) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval
        (PRF.prfExperiment sampleBaseKey S.aead.extract
          (sframeRatchetToExtract S sampleAeadKey sampleSalt j A) false) =
      ratchetChainHybrid S A j.val := by
  simp only [PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, sframeRatchetToExtract,
    ratchetChainHybrid, ProbComp.eval_bind, hBase, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin,
    hKey, hSalt, PMF.pi_uniformOfFintype]
  pmf_swap with aeadKeys salts curBase
  change ProbComp.eval (sframeMuRealRunWith S.aead
    (fun i => if i.val < j.val then aeadKeys i else if i = j then epochAeadKey S j curBase
      else epochAeadKey S i (ratchetFrom S (j.val + 1) (ratchetStep S curBase) i.val))
    (fun i => if i.val < j.val then salts i else if i = j then epochSalt S j curBase
      else epochSalt S i (ratchetFrom S (j.val + 1) (ratchetStep S curBase) i.val))
    (A (ratchetFrom S (j.val + 1) (ratchetStep S curBase) E))) = _
  rw [ratchet_extract_hybrid_eq S j curBase aeadKeys (epochAeadKey S),
    ratchet_extract_hybrid_eq S j curBase salts (epochSalt S),
    ← ratchetFrom_succ S j.isLt curBase]

private theorem eval_ideal_sframeRatchetToExtract [DecidableEq CTR] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin E) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval
        (PRF.prfExperiment sampleBaseKey S.aead.extract
          (sframeRatchetToExtract S sampleAeadKey sampleSalt j A) true) =
      ratchetMidHybrid S A j := by
  simp only [PRF.prfExperiment, ↓reduceIte, sframeRatchetToExtract, ratchetMidHybrid,
    ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbComp.eval_replicateFin, hKey,
    hSalt, PMF.pi_uniformOfFintype, memoize, List.lookup_nil,
    ProbComp.eval_uniform, pmf_norm, PMF.map_id']

private theorem eval_real_sframeRatchetToExpand [DecidableEq CTR] [DecidableEq ExpandLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype KeyOut] [Nonempty KeyOut]
    [Fintype AEADKey] [Nonempty AEADKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin E) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval
        (PRF.prfExperiment (ProbComp.uniform PRK) S.aead.expand
          (sframeRatchetToExpand S sampleAeadKey sampleSalt j A) false) =
      ratchetMidHybrid S A j := by
  simp only [PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, sframeRatchetToExpand,
    ratchetMidHybrid, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin,
    hKey, hSalt, PMF.pi_uniformOfFintype]
  pmf_swap with aeadKeys salts prkJ
  rfl

private theorem eval_ideal_sframeRatchetToExpand [DecidableEq CTR] [DecidableEq ExpandLabel]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (j : Fin E)
    (hKeySalt : S.aead.keyLabel j ≠ S.aead.saltLabel j)
    (hKeyRatchet : S.aead.keyLabel j ≠ S.ratchetLabel)
    (hSaltRatchet : S.aead.saltLabel j ≠ S.ratchetLabel)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.aead.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.aead.toSalt = PMF.uniformOfFintype Salt)
    (hToNext : (PMF.uniformOfFintype KeyOut).map S.toNextBaseKey = PMF.uniformOfFintype BaseKey)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ProbComp.eval
        (PRF.prfExperiment (ProbComp.uniform PRK) S.aead.expand
          (sframeRatchetToExpand S sampleAeadKey sampleSalt j A) true) =
      ratchetChainHybrid S A (j.val + 1) := by
  have h1 : (S.aead.saltLabel j == S.aead.keyLabel j) = false :=
    beq_eq_false_iff_ne.mpr hKeySalt.symm
  have h2 : (S.ratchetLabel == S.aead.saltLabel j) = false :=
    beq_eq_false_iff_ne.mpr hSaltRatchet.symm
  have h3 : (S.ratchetLabel == S.aead.keyLabel j) = false :=
    beq_eq_false_iff_ne.mpr hKeyRatchet.symm
  simp only [PRF.prfExperiment, ↓reduceIte, sframeRatchetToExpand, ratchetChainHybrid,
    ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbComp.eval_replicateFin, hKey,
    hSalt, PMF.pi_uniformOfFintype, memoize, List.lookup_nil,
    List.lookup_cons, h1, h2, h3, ProbComp.eval_uniform, pmf_norm, PMF.map_id']
  conv_rhs =>
    rw [PMF.bind_uniformOfFintype_update j]
    enter [2, ek, 2, aeadKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  conv_rhs =>
    simp only [PMF.bind_comm (PMF.uniformOfFintype (Fin E → _)) (PMF.uniformOfFintype Salt),
      PMF.bind_comm (PMF.uniformOfFintype (Fin E → _)) (PMF.uniformOfFintype BaseKey)]
    enter [2, ek, 2, s]
    rw [← PMF.bind_uniformOfFintype_comp hToNext]
  conv_rhs =>
    enter [2, ek]
    rw [← PMF.bind_uniformOfFintype_comp hToSalt]
  conv_rhs =>
    rw [← PMF.bind_uniformOfFintype_comp hToKey]
  pmf_swap with kOut sOut rOut aeadKeys salts
  rw [Game.hybridFamily_step_ideal j (S.aead.toAeadKey kOut) aeadKeys
      (fun i => epochAeadKey S i (ratchetFrom S (j.val + 1) (S.toNextBaseKey rOut) i.val)),
    Game.hybridFamily_step_ideal j (S.aead.toSalt sOut) salts
      (fun i => epochSalt S i (ratchetFrom S (j.val + 1) (S.toNextBaseKey rOut) i.val))]

private noncomputable def ratchetAeadHybrid [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT)
    (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) (j : ℕ) : Game :=
  (PMF.uniformOfFintype BaseKey).bind fun finalBase =>
    cpaAeadHybrid S.aead sampleCt (A finalBase) j

private theorem ratchetChainHybrid_E_eq_aeadHybrid_zero [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (sampleCt : PT → ProbComp CT) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ratchetChainHybrid S A E = ratchetAeadHybrid S sampleCt A 0 := by
  simp only [ratchetChainHybrid, ratchetAeadHybrid, cpaAeadHybrid_zero_eq, Game.hybridFamily_self,
    ratchetFrom_self]
  pmf_swap with finalBase aeadKeys salts
  rfl

private theorem ratchetAeadHybrid_E_eq_ideal [DecidableEq CTR]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {sampleBaseKey : ProbComp BaseKey}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (sampleCt : PT → ProbComp CT) (A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT) :
    ratchetAeadHybrid S sampleCt A E =
      ProbComp.eval (sframeRatchetFSIdeal S sampleBaseKey sampleCt A) := by
  simp only [ratchetAeadHybrid, sframeRatchetFSIdeal, ProbComp.eval_bind, hBase,
    cpaAeadHybrid_u_eq_ideal]

private theorem eval_real_sframeRatchetToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {validCtr : Set CTR}
    (hNonceInj : ∀ s : Salt, Set.InjOn (S.aead.deriveNonce s) validCtr)
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin E)
    {A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT}
    (hCtr : ∀ bk, (A bk).QueriesSatisfy fun q => q.ctr ∈ validCtr) :
    ProbComp.eval (baseIndDollarReal S.aead.baseAead sampleAeadKey S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      ratchetAeadHybrid S sampleCt A j.val := by
  have hcomm :
      ProbComp.eval (baseIndDollarReal S.aead.baseAead sampleAeadKey S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      (PMF.uniformOfFintype BaseKey).bind fun finalBase =>
        ProbComp.eval (baseIndDollarReal S.aead.baseAead sampleAeadKey S.aead.validMsg
          (sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (A finalBase))) := by
    simp only [baseIndDollarReal, sframeRatchetToBaseAead, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, hBase, pmf_norm]
    pmf_swap with finalBase k
    rfl
  rw [hcomm]
  refine congrArg (PMF.bind _) (funext fun finalBase => ?_)
  exact eval_real_sframeMuCpaToBaseAead S.aead hNonceInj hKey hSalt sampleCt j (hCtr finalBase)

private theorem eval_ideal_sframeRatchetToBaseAead [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    {validCtr : Set CTR}
    (hNonceInj : ∀ s : Salt, Set.InjOn (S.aead.deriveNonce s) validCtr)
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT) (j : Fin E)
    {A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT}
    (hCtr : ∀ bk, (A bk).QueriesSatisfy fun q => q.ctr ∈ validCtr) :
    ProbComp.eval (baseIndDollarIdeal sampleCt S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      ratchetAeadHybrid S sampleCt A (j.val + 1) := by
  have hcomm :
      ProbComp.eval (baseIndDollarIdeal sampleCt S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) =
      (PMF.uniformOfFintype BaseKey).bind fun finalBase =>
        ProbComp.eval (baseIndDollarIdeal sampleCt S.aead.validMsg
          (sframeMuCpaToBaseAead S.aead sampleAeadKey sampleSalt sampleCt j (A finalBase))) := by
    simp only [baseIndDollarIdeal, sframeRatchetToBaseAead, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, hBase, pmf_norm]
  rw [hcomm]
  refine congrArg (PMF.bind _) (funext fun finalBase => ?_)
  exact eval_ideal_sframeMuCpaToBaseAead S.aead hNonceInj hKey hSalt sampleCt j (hCtr finalBase)

/-- **Forward Secrecy Reduction for RFC 9605 Epoch/KID Key Ratcheting**:
even when the adversary receives the compromised post-ratchet base key `base_key_E` at epoch `E`,
under pairwise distinct per-epoch key/salt/ratchet labels (`keyLabel j`, `saltLabel j`,
`ratchetLabel`), uniform-preserving `toAeadKey`/`toSalt`/`toNextBaseKey`, and salt-XOR nonces
injective (`Set.InjOn`) on an admissible counter domain `validCtr`, the distinguishing advantage
of any adversary querying counters in `validCtr` between real ratcheted past-epoch ciphertexts
(jointly with the real `base_key_E`) and random past-epoch ciphertexts (jointly with an independent
uniform `base_key_E`) is bounded by:
`∑ j : Fin E, PRF.prfAdvantage sampleBaseKey S.aead.extract (sframeRatchetToExtract ... j A) +`
`∑ j : Fin E, PRF.prfAdvantage (ProbComp.uniform PRK) S.aead.expand`
`  (sframeRatchetToExpand ... j A) +`
`∑ j : Fin E, baseIndDollarAdv S.aead.baseAead sampleAeadKey sampleCt S.aead.validMsg`
`  (sframeRatchetToBaseAead ... j A)`. -/
theorem advantage_sframeRatchetFS_le [DecidableEq CTR] [DecidableEq Nonce]
    [Fintype BaseKey] [Nonempty BaseKey] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype AEADKey] [Nonempty AEADKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hKeySalt : ∀ j : Fin E, S.aead.keyLabel j ≠ S.aead.saltLabel j)
    (hKeyRatchet : ∀ j : Fin E, S.aead.keyLabel j ≠ S.ratchetLabel)
    (hSaltRatchet : ∀ j : Fin E, S.aead.saltLabel j ≠ S.ratchetLabel)
    (hToKey : (PMF.uniformOfFintype KeyOut).map S.aead.toAeadKey = PMF.uniformOfFintype AEADKey)
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.aead.toSalt = PMF.uniformOfFintype Salt)
    (hToNext : (PMF.uniformOfFintype KeyOut).map S.toNextBaseKey = PMF.uniformOfFintype BaseKey)
    {validCtr : Set CTR}
    (hNonceInj : ∀ s : Salt, Set.InjOn (S.aead.deriveNonce s) validCtr)
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hKey : ProbComp.eval sampleAeadKey = PMF.uniformOfFintype AEADKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (sampleCt : PT → ProbComp CT)
    {A : BaseKey → MuIndDollarAdversary E CTR AAD PT CT}
    (hCtr : ∀ bk, (A bk).QueriesSatisfy fun q => q.ctr ∈ validCtr) :
    Game.advantage
        (ProbComp.eval (sframeRatchetFSReal S sampleBaseKey A))
        (ProbComp.eval (sframeRatchetFSIdeal S sampleBaseKey sampleCt A)) ≤
      (∑ j : Fin E, PRF.prfAdvantage sampleBaseKey S.aead.extract
        (sframeRatchetToExtract S sampleAeadKey sampleSalt j A)) +
      (∑ j : Fin E, PRF.prfAdvantage (ProbComp.uniform PRK) S.aead.expand
        (sframeRatchetToExpand S sampleAeadKey sampleSalt j A)) +
      (∑ j : Fin E,
        baseIndDollarAdv S.aead.baseAead sampleAeadKey sampleCt S.aead.validMsg
          (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A)) := by
  have hchain :
      Game.advantage (ratchetChainHybrid S A 0) (ratchetChainHybrid S A E) ≤
        (∑ j : Fin E, PRF.prfAdvantage sampleBaseKey S.aead.extract
          (sframeRatchetToExtract S sampleAeadKey sampleSalt j A)) +
        (∑ j : Fin E, PRF.prfAdvantage (ProbComp.uniform PRK) S.aead.expand
          (sframeRatchetToExpand S sampleAeadKey sampleSalt j A)) := by
    rw [← Finset.sum_add_distrib]
    hybrid_step
    intro j
    dsimp only [PRF.prfAdvantage, Experiment.advantage]
    rw [eval_real_sframeRatchetToExtract S hBase hKey hSalt j A,
      eval_ideal_sframeRatchetToExtract S hKey hSalt j A,
      eval_real_sframeRatchetToExpand S hKey hSalt j A,
      eval_ideal_sframeRatchetToExpand S j (hKeySalt j) (hKeyRatchet j) (hSaltRatchet j)
        hToKey hToSalt hToNext hKey hSalt A]
    game_trans [ratchetMidHybrid S A j] using [le_rfl, le_rfl]
  have haead : Game.advantage (ratchetAeadHybrid S sampleCt A 0)
      (ratchetAeadHybrid S sampleCt A E) ≤
      ∑ j : Fin E, baseIndDollarAdv S.aead.baseAead sampleAeadKey sampleCt S.aead.validMsg
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j A) := by
    hybrid_step
    intro j
    rw [baseIndDollarAdv,
      eval_real_sframeRatchetToBaseAead S hNonceInj hBase hKey hSalt sampleCt j hCtr,
      eval_ideal_sframeRatchetToBaseAead S hNonceInj hBase hKey hSalt sampleCt j hCtr]
  rw [eval_sframeRatchetFSReal_eq_chainHybrid_zero S hBase A,
    ← ratchetAeadHybrid_E_eq_ideal S hBase sampleCt A]
  rw [ratchetChainHybrid_E_eq_aeadHybrid_zero S sampleCt A] at hchain
  game_trans [ratchetAeadHybrid S sampleCt A 0] using [hchain, haead]

/-! ### Positive and negative boundary witnesses -/

/-- Positive witness: `advantage_sframeRatchetFS_le` instantiates non-vacuously with unbounded
`CTR = ℕ`, fixed-width `Nonce = BitVec 96`, and `List UInt8` HKDF labels and AAD over the RFC 9605
counter range `validCtr = {c | c < 2 ^ 64}`. -/
private example :
    let S : SFrameRatchetScheme 1 (BitVec 8) (List UInt8) (BitVec 8) (List UInt8) (BitVec 8)
        (BitVec 8) (BitVec 8) ℕ (BitVec 96) (List UInt8) (BitVec 8) (BitVec 8) :=
      { aead :=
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
        ratchetLabel := [3]
        toNextBaseKey := id }
    let A : BitVec 8 →
        ProbOracleComp (fun _ : MuEncQuery 1 ℕ (List UInt8) (BitVec 8) => Option (BitVec 8))
          Bool := fun bk => do
      let _ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ (List UInt8) (BitVec 8) => Option (BitVec 8))
        ⟨0, 0, [1], bk⟩
      let _ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ (List UInt8) (BitVec 8) => Option (BitVec 8))
        ⟨0, 1, [2], bk ^^^ 1#8⟩
      pure true
    Game.advantage
        (ProbComp.eval (sframeRatchetFSReal S (ProbComp.uniform (BitVec 8)) A))
        (ProbComp.eval (sframeRatchetFSIdeal S (ProbComp.uniform (BitVec 8))
          (fun _ => ProbComp.uniform (BitVec 8)) A)) ≤
      (∑ j : Fin 1, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) S.aead.extract
        (sframeRatchetToExtract S (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j A)) +
      (∑ j : Fin 1, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) S.aead.expand
        (sframeRatchetToExpand S (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) j A)) +
      (∑ j : Fin 1, baseIndDollarAdv S.aead.baseAead (ProbComp.uniform (BitVec 8))
        (fun _ => ProbComp.uniform (BitVec 8)) S.aead.validMsg
        (sframeRatchetToBaseAead S (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (fun _ => ProbComp.uniform (BitVec 8)) j A)) := by
  intro S A
  have hInj : ∀ s : BitVec 8, Set.InjOn (S.aead.deriveNonce s) {c : ℕ | c < 2 ^ 64} := by
    intro s c₁ hc₁ c₂ hc₂ h
    have hx := congrArg (BitVec.zeroExtend 96 s ^^^ ·) h
    simp only [S, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hx
    have hn := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_ofNat] at hn
    simp only [Set.mem_ofPred_eq] at hc₁ hc₂
    omega
  have hCtr : ∀ bk, (A bk).QueriesSatisfy fun q => q.ctr ∈ {c : ℕ | c < 2 ^ 64} := fun _ =>
    OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by norm_num, fun _ =>
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by norm_num, fun _ =>
        OracleComp.QueriesSatisfy.pure _⟩⟩
  exact advantage_sframeRatchetFS_le S (fun _ => by dsimp [S]; decide)
    (fun _ => by dsimp [S]; decide) (fun _ => by dsimp [S]; decide)
    (by simp [S, PMF.map_id]) (by simp [S, PMF.map_id]) (by simp [S, PMF.map_id]) hInj
    (ProbComp.eval_uniform _) (ProbComp.eval_uniform _) (ProbComp.eval_uniform _)
    (fun _ => ProbComp.uniform (BitVec 8)) hCtr

/-- Negative boundary witness: querying colliding counters (`0` and `256` under an 8-bit nonce) on
distinct plaintexts (`0#2` and `1#2`) exposes a two-time-pad XOR cancellation and yields
distinguishing advantage `3 / 4` in `sframeRatchetFSReal` vs `sframeRatchetFSIdeal`. -/
private example :
    let S : SFrameRatchetScheme 1 (BitVec 8) (List UInt8) (BitVec 8) (List UInt8) (BitVec 8)
        (BitVec 8) (BitVec 8) ℕ (BitVec 8) Unit (BitVec 2) (BitVec 2) :=
      { aead :=
          { extract := fun k _ => k
            extractLabel := [0]
            expand := fun prk _ => prk
            keyLabel := fun _ => [1]
            saltLabel := fun _ => [2]
            toAeadKey := id
            toSalt := id
            deriveNonce := fun s ctr => s ^^^ BitVec.ofNat 8 ctr
            baseAead :=
              { encrypt := fun k m _ n => m ^^^ (k ^^^ n).truncate 2
                decrypt := fun k c _ n => some (c ^^^ (k ^^^ n).truncate 2) }
            validMsg := fun _ => true }
        ratchetLabel := [3]
        toNextBaseKey := id }
    let A : BitVec 8 →
        ProbOracleComp (fun _ : MuEncQuery 1 ℕ Unit (BitVec 2) => Option (BitVec 2))
          Bool := fun _ => do
      let c₁ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ Unit (BitVec 2) => Option (BitVec 2)) ⟨0, 0, (), 0#2⟩
      let c₂ ← ProbOracleComp.query
        (spec := fun _ : MuEncQuery 1 ℕ Unit (BitVec 2) => Option (BitVec 2)) ⟨0, 256, (), 1#2⟩
      pure (decide (c₁ = c₂.map (· ^^^ 1#2)))
    Game.advantage
        (ProbComp.eval (sframeRatchetFSReal S (ProbComp.uniform (BitVec 8)) A))
        (ProbComp.eval (sframeRatchetFSIdeal S (ProbComp.uniform (BitVec 8))
          (fun _ => ProbComp.uniform (BitVec 2)) A)) =
      3 / 4 := by
  intro S A
  have hwrap : BitVec.ofNat 8 256 = BitVec.ofNat 8 0 := by decide
  have hxor : ∀ x : BitVec 2, (0#2 ^^^ x) = ((1#2 ^^^ x) ^^^ 1#2) := by decide
  have hReal : ProbComp.eval (sframeRatchetFSReal S (ProbComp.uniform (BitVec 8)) A) =
      PMF.pure true := by
    simp only [sframeRatchetFSReal, sframeMuRealRunWith, A, ProbComp.eval_bind,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbComp.eval_pure]
    simp [sframeMuRealOracle, S, hwrap, hxor, PMF.bind_const]
  rw [hReal, Game.advantage_pure_true_left, Game.failProbability]
  have hIdealBind : ProbComp.eval (sframeRatchetFSIdeal S (ProbComp.uniform (BitVec 8))
      (fun _ => ProbComp.uniform (BitVec 2)) A) =
      (PMF.uniformOfFintype (BitVec 2)).bind fun c₁ =>
        (PMF.uniformOfFintype (BitVec 2)).bind fun c₂ =>
          PMF.pure (decide (c₂ ^^^ 1#2 = c₁)) := by
    simp only [sframeRatchetFSIdeal, sframeMuIndDollarIdeal, A, ProbComp.eval_bind,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbComp.eval_pure]
    simp [S, PMF.bind_const, PMF.map]
  have hEval : ProbComp.eval (sframeRatchetFSIdeal S (ProbComp.uniform (BitVec 8))
      (fun _ => ProbComp.uniform (BitVec 2)) A) false = 3 / 4 := by
    rw [hIdealBind]
    have hcard : (Fintype.card (BitVec 2) : ENNReal) = 4 := by
      exact_mod_cast (by decide : Fintype.card (BitVec 2) = 4)
    have hinv : ∀ x : BitVec 2, (x ^^^ 1#2) ^^^ 1#2 = x := by decide
    have hsum : ∀ b₁ : BitVec 2,
        (∑ b₂ : BitVec 2, (PMF.pure (decide (b₂ ^^^ 1#2 = b₁))) false) = 3 := by
      intro b₁
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (b₁ ^^^ 1#2))]
      have hne : ∀ b₂ ∈ Finset.univ.erase (b₁ ^^^ 1#2),
          (PMF.pure (decide (b₂ ^^^ 1#2 = b₁))) false = 1 := fun b₂ hb => by
        have h : b₂ ^^^ 1#2 ≠ b₁ := fun heq =>
          (Finset.mem_erase.mp hb).1 (by rw [← heq, hinv])
        simp [PMF.pure_apply, h]
      rw [Finset.sum_congr rfl hne, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        show Fintype.card (BitVec 2) = 4 by decide]
      simp [PMF.pure_apply, hinv]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, hcard, tsum_fintype, ← Finset.mul_sum,
      hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc (4 : ENNReal)⁻¹ 4 3, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_mul, mul_comm, div_eq_mul_inv]
  simp [hEval, ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]

end RatchetForwardSecrecy

end Cslib.Crypto.Protocols.SFrame
