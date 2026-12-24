/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Crypto.Protocols.DAP.Games
public import CslibFrontier.Crypto.Protocols.DAP.Spec
public import CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity
public import CslibFrontier.Crypto.Protocols.VDAF.Basic
public import CslibFrontier.Crypto.Protocols.VDAF.Prio3
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# DAP Report Confidentiality and Static Semi-Honest Passive Single-Corrupt-Aggregator Privacy

This module composes the merged `HPKE` (`CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity`) and
`VDAF` (`CslibFrontier.Crypto.Protocols.VDAF.{Basic,Prio3}`) libraries read-only to prove
intermediate fixed-instance concrete reduction lemmas for the Distributed Aggregation Protocol
(`draft-ietf-ppm-dap`, locator not verified; tracking issue `#18410`):

1. **DAP report confidentiality from Base-mode HPKE `IND-CCA2` + AAD binding:**
   `dapToHpkeBaseAdv` translates every `DAPReportConfAdv` query into an `HPKEBaseCCAAdv` query
   bound to `(dapWordInfo labelBits targetRole, dapWordAAD taskId metaBits publicShare)`. Because
   `dapWordAAD_injective` makes the AAD framing injective, challenge rejection matches identically
   (`eval_dapReportConfExperiment_eq_hpkeBase`), yielding the fixed-instance concrete bound
   `dap_reportConf_adv_le` via `HPKE.hpkeBase_indCca2_adv_le`. Dynamic-input helpers
   (`isOraclePPTOn_dapToHpkeBaseAdv_choose`, `isOraclePPTOn_dapToHpkeBaseAdv_guess`,
   `isOraclePPTOn_dapKemRed`, `isOraclePPTOn_dapAeadRed_guess`) bound runtime polynomially in
   bit-string inputs while holding fixed scheme parameters constant; the `encUnit`-domain helpers
   (`isOraclePPTOn_dapKdfRed_fixedInstance`, `isPPTOn_dapAeadRed_choose_fixedInstance`) inherit
   `HPKE.BaseSecurity`'s fixed-instance `kdfPrfExperiment`/`AEADCCAAdv.choose` interface and
   certify only fixed-instance finite-time fair-coin realizability (not uniform polynomial runtime
   in a growing security parameter; uniform lifting / bounded concrete resource accounting is
   tracked in `#18408` / `#5293`).
   Note on `Spec.lean` bridge (`#18410`, `#18314`): `dapReportConfExperiment` and
   `dapEncryptOnePayload` operate over abstract word-level `(E, ks, aead)` with `dapWordInfo`
   (matching `Spec.dapInputShareInfo` via `bytesToBitsBE_dapInputShareInfo`) and bit-level
   `dapWordAAD` (`encTripleBits`), rather than byte-level `Spec.InputShareAad.encode`,
   `uploadReport`, `openLeaderShare`, `openHelperShare`, or `runDAPBatch`.
2. **Multi-report HPKE share-encryption hybrid with a certified 0-query reduction:**
   `dapMultiReportHpkeRed` replaces every honest-aggregator encrypted input share across `N`
   reports with an HPKE encryption of a fixed dummy share (`dap_multiReport_hpke_hybrid_le`),
   with zero Phase-1 oracle queries (`q₁ = 0`), a uniform oracle-PPT certificate
   `isOraclePPTOn_dapMultiReportHpkeRed_choose` parameterized over scaling transcript parameters
   `param : Param`, unary report index `idx`, and `pkHon`, and dynamic-input oracle-PPT certificate
   `isOraclePPTOn_dapMultiReportHpkeRed_guess`.
3. **Intermediate static semi-honest passive fresh-per-batch-`verifyKey` single-corrupt-aggregator
   DAP privacy & anti-replay batch isolation (falls short of full active/malicious-aggregator DAP
   privacy, tracked in `#18410` and `#18077`):**
   Clients in a shared upload pool `uploads` shard each measurement **once**
   (`dapSingleUploadMultiBatchTranscript`), each batch in `batchPlan` samples a fresh per-batch
   `vk ← v.sampleVerifyKey` and prepares the already-uploaded shares selected by its `reportId`
   list, and every uncollected report in `dapUncollectedReports uploads batchPlan` also exposes its
   upload-time view (`DAPUploadView`: `publicShare` and corrupt share `I.restrict inputShares`) and
   its HPKE-encrypted honest-aggregator share (`j₀`) so all `uploads.length` uploaded reports remain
   in the adversary view and hybrid sum.
   - **Corruption, adaptivity, and oracle model (`#18410`):**
     - **Static & semi-honest:** the single-corrupt-aggregator coalition
       `I = Finset.univ.erase j₀` is fixed before `E.keyGen`, and both aggregators run `v.runPrep`
       and `v.aggregate` honestly (matching `VDAF.IsTPrivate`).
     - **Non-adaptive & honest-client-only:** `uploads` and `batchPlan` are fixed before `pkHon`,
       shares, or prior batch outputs; every upload is honestly sharded via `v.shard`, all
       collected reports carry valid measurements, and uncollected reports are never prepared (no
       malicious-client or prepared-then-dropped reports).
     - **Passive 0-oracle distinguisher `D` (CPA-level only):** `D` receives no HPKE decryption or
       VDAF preparation oracle, so `dapMultiReportHpkeRed` issues `0` oracle queries in both phases
       (the RHS `kemIndCcaExperiment`/`aeadIndCcaExperiment` terms are invoked only by a 0-query
       adversary, separated below from active 1-query CCA via an AAD-ignoring OTP witness).
     - **Fresh-per-batch `verifyKey` (`#18410`):** `dapSingleUploadMultiBatchTranscript` and
       `dapRealMultiBatchTranscript` sample an independent `vk ← v.sampleVerifyKey` per batch in
       `batchPlan`, matching single-batch `VDAF.Basic.IsTPrivate` and `VDAF.Prio3`'s per-batch
       `query_rand` rather than a single task-wide `verifyKey` shared across batches (task-wide
       shared-`vk` multi-batch privacy remains open under `#18410` and is separated below by an
       explicit negative witness).
     - **Computationally unbounded IT simulators & transcript efficiency:** `(sim, simUpload)` are
       computationally unbounded information-theoretic simulators inherited from `VDAF.IsTPrivate`
       / `hUploadPriv`. For fair-coin 2-aggregator VDAFs,
       `isPPTOn_dapSingleUploadMultiBatchTranscript` certifies
       `dapSingleUploadMultiBatchTranscript` uniformly in encoded `(uploads, batchPlan)`.
       For `VDAF.prio3SingleChallengeCore` (`#18077`, intermediate single-challenge IT core, not
       full computational CFRG `Prio3`), exact uniform sampling over odd-prime fields `F` (e.g.,
       `ZMod 17`) or non-power-of-two `|flp.Challenge| = |F| - numMul` is not fair-coin
       `IsPPTOn`-realizable, so `realTr` in the `Prio3` instantiation is uncertified.
   - Whenever `batchPlan` satisfies `BatchCollectionValid minBatchSize` (preventing within-batch
     Sybil replay and cross-batch overlap, `dap_batchCollectionValid_no_cross_batch_overlap`),
     `List.nodup_flatten` implies collected and uncollected reports partition `uploads` disjointly,
     so `eval_dapSingleUploadMultiBatchTranscript_eq_real` equates the single-upload distribution
     with independent sharding (`dapRealMultiBatchTranscript`). For any 2-aggregator VDAF `v`
     satisfying `v.IsTPrivate 1 valid aggFn` and single-report upload shard privacy,
     `dap_staticSemiHonest_passive_freshVk_privacy_le` produces unbounded IT simulators
     `(sim, simUpload)` (independent of HPKE primitives, encodings, `uploads`, `batchPlan`, and
     passive distinguisher `D`) bounding the advantage by a sum over all `uploads.length` reports
     (fixed-instance concrete bound lemma matching `HPKE.BaseSecurity`; not an asymptotic
     `Negligible` theorem).
     `dap_prio3SingleChallengeCore_staticSemiHonest_passive_freshVk_privacy_le` discharges upload
     shard privacy directly via `ProbComp.eval_restrict_sampleAdditiveShares` and instantiates the
     bound for `VDAF.prio3SingleChallengeCore` + `HPKE.BaseSecurity`.

## Main definitions and theorems

* `dapToHpkeBaseAdv`, `eval_dapReportConfExperiment_eq_hpkeBase`, `dap_reportConf_adv_le`:
  fixed-instance concrete DAP report confidentiality from HPKE `IND-CCA2` + AAD binding.
* `isOraclePPTOn_dapToHpkeBaseAdv_choose`, `isOraclePPTOn_dapToHpkeBaseAdv_guess`,
  `isOraclePPTOn_dapKemRed`, `isOraclePPTOn_dapAeadRed_guess`: dynamic-input oracle-PPT reduction
  helpers (holding fixed scheme parameters constant).
* `isOraclePPTOn_dapKdfRed_fixedInstance`, `isPPTOn_dapAeadRed_choose_fixedInstance`:
  fixed-instance finite-time fair-coin realizability helpers on `encUnit` (`#18408` / `#5293`).
* `DAPEncryptedPayload`, `dapEncryptPayloads`, `dapMultiReportView`, `dapMultiReportDummyView`,
  `dapMultiReportHpkeRed`, `isOraclePPTOn_dapMultiReportHpkeRed_choose`,
  `isOraclePPTOn_dapMultiReportHpkeRed_guess`, `dap_multiReport_hpke_hybrid_le`: certified
  multi-report HPKE share-encryption hybrid.
* `DAPBatchReport`, `DAPUploadView`, `dapResolveBatch`, `dapUncollectedReports`,
  `dap_batchCollectionValid_no_cross_batch_overlap`, `dapSingleUploadMultiBatchTranscript`,
  `isPPTOn_dapSingleUploadMultiBatchTranscript`, `dapRealMultiBatchTranscript`,
  `dapIdealMultiBatchTranscript`, `eval_dapSingleUploadMultiBatchTranscript_eq_real`,
  `dap_staticSemiHonest_passive_freshVk_privacy_le`,
  `dap_prio3SingleChallengeCore_staticSemiHonest_passive_freshVk_privacy_le`: intermediate
  fixed-instance concrete static semi-honest passive fresh-per-batch-`verifyKey`
  single-corrupt-aggregator DAP privacy bounds and uniform fair-coin transcript efficiency.
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib.Crypto Probability
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.VDAF
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. DAP Report Confidentiality from Base-Mode HPKE `IND-CCA2` + AAD Binding -/

private def dapQueryToHpkeHandler (labelBits : List Bool) (targetRole : Role) (pad : ℕ)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decDAPReportQuery.decode req.2
  List.take (q.ct.length + pad + 1) <$> ProbOracleComp.query ((), encHPKEBaseQuery
    ⟨q.enc, dapWordInfo labelBits targetRole,
      dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩)

/-- Explicit reduction adversary lifting any two-stage DAP report-confidentiality adversary `A` to
an `HPKEBaseCCAAdv` against `hpkeBaseIndCca2Experiment`, capping each HPKE decryption-oracle reply
at `q.ct.length + pad + 1` bits (sufficient for any AEAD satisfying `hPtLen`). -/
def dapToHpkeBaseAdv (labelBits : List Bool) (targetRole : Role) (pad : ℕ)
    (A : DAPReportConfAdv) : HPKEBaseCCAAdv where
  choose pk := do
    let c ← OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (dapQueryToHpkeHandler labelBits targetRole pad))
      (A.choose pk)
    pure ⟨c.share₀, c.share₁, dapWordInfo labelBits targetRole,
      dapWordAAD c.taskId c.metaBits c.publicShare, c.state⟩
  guess st encStar ctStar :=
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (dapQueryToHpkeHandler labelBits targetRole pad))
      (A.guess st encStar ctStar)

/-- Composed KEM-CCA reduction for DAP report confidentiality. -/
noncomputable abbrev dapKemRed (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : DAPReportConfAdv) :
    KEM.Challenge (List Bool) (List Bool) (List Bool) → FunctionOracleComp Unit Bool :=
  hpkeBaseKemRed ks aead valid ssLen (dapToHpkeBaseAdv labelBits targetRole pad A)

/-- Composed KDF-PRF reduction for DAP report confidentiality. -/
noncomputable abbrev dapKdfRed (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (knCap pad : ℕ) (A : DAPReportConfAdv) :
    FunctionOracleComp Unit Bool :=
  hpkeBaseKdfRed E ks aead valid knCap (dapToHpkeBaseAdv labelBits targetRole pad A)

/-- Composed AEAD-CCA reduction for DAP report confidentiality. -/
noncomputable abbrev dapAeadRed (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) (A : DAPReportConfAdv) :
    AEADCCAAdv :=
  hpkeBaseAeadRed E ks sampleKN aead pad (dapToHpkeBaseAdv labelBits targetRole pad A)

private theorem dapQuery_beq_eq_hpkeBaseQuery_beq (labelBits : List Bool) (targetRole : Role)
    (q : DAPReportQuery) (encStar taskId metaBits publicShare ctStar : List Bool) :
    ((⟨q.enc, dapWordInfo labelBits targetRole,
        dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩ : HPKEBaseQuery) ==
      ⟨encStar, dapWordInfo labelBits targetRole,
        dapWordAAD taskId metaBits publicShare, ctStar⟩) =
      (q == ⟨encStar, taskId, metaBits, publicShare, ctStar⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have henc : q.enc = encStar := congrArg HPKEBaseQuery.enc h
    have haad : dapWordAAD q.taskId q.metaBits q.publicShare =
        dapWordAAD taskId metaBits publicShare := congrArg HPKEBaseQuery.aad h
    have hct : q.ct = ctStar := congrArg HPKEBaseQuery.ct h
    obtain ⟨ht, hm, hp⟩ := dapWordAAD_injective haad
    cases q
    simp_all
  · intro h
    subst h
    rfl

private theorem take_encSilentOption_dapReportOpenFn
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (sk : List Bool) (q : DAPReportQuery) :
    (encSilentOption encBits (dapReportOpenFn E ks aead labelBits targetRole sk q)).take
        (q.ct.length + pad + 1) =
      encSilentOption encBits (dapReportOpenFn E ks aead labelBits targetRole sk q) := by
  apply List.take_of_length_le
  cases hopen : dapReportOpenFn E ks aead labelBits targetRole sk q with
  | none => simp [encSilentOption]
  | some m =>
    simp only [dapReportOpenFn, Option.bind_eq_some_iff] at hopen
    rcases hopen with ⟨ss, _, hdec⟩
    have hm := hPtLen _ q.ct _ _ m hdec
    simp only [encSilentOption, encOption, Function.Embedding.coeFn_mk, Option.elim_some,
      encBits_apply, List.length_cons]
    omega

/-- **Exact experiment equivalence:** running `dapReportConfExperiment` with `A` has the exact
same distribution as running `hpkeBaseIndCca2Experiment` with `dapToHpkeBaseAdv`. Injectivity of
`dapWordAAD` guarantees identical Phase-2 challenge-ciphertext rejection, and `hPtLen` guarantees
that the reply cap `q.ct.length + pad + 1` is lossless. -/
theorem eval_dapReportConfExperiment_eq_hpkeBase
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : DAPReportConfAdv) (bit : Bool) :
    ProbComp.eval (dapReportConfExperiment E ks aead labelBits targetRole valid A bit) =
      ProbComp.eval (hpkeBaseIndCca2Experiment E ks aead valid
        (dapToHpkeBaseAdv labelBits targetRole pad A) bit) := by
  let toHpkeQ (q : DAPReportQuery) : HPKEBaseQuery :=
    ⟨q.enc, dapWordInfo labelBits targetRole, dapWordAAD q.taskId q.metaBits q.publicShare, q.ct⟩
  simp only [dapReportConfExperiment, hpkeBaseIndCca2Experiment, dapToHpkeBaseAdv,
    dapQueryToHpkeHandler, runWith_norm, pmf_norm]
  congr 1; funext keys
  have h1 :
      OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool =>
            PMF.pure (encSilentOption encBits
              (dapReportOpenFn E ks aead labelBits targetRole keys.2
                (decDAPReportQuery.decode req.2))))
          (A.choose keys.1) =
        OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun req : Unit × List Bool =>
            PMF.pure ((hpkeBasePhase1Oracle E ks aead keys.2
              ((), encHPKEBaseQuery (toHpkeQ (decDAPReportQuery.decode req.2)))).take
                ((decDAPReportQuery.decode req.2).ct.length + pad + 1)))
          (A.choose keys.1) := by
    congr 2; funext req
    simp only [hpkeBasePhase1Oracle, decHPKEBaseQuery.decode_enc]
    exact congrArg PMF.pure
      (take_encSilentOption_dapReportOpenFn E ks aead labelBits targetRole hPtLen keys.2 _).symm
  rw [h1]
  congr 1; funext choice
  cases valid choice.share₀ choice.share₁
  · rfl
  · simp only [↓reduceIte, ProbComp.eval_bind, dapQueryToHpkeHandler, runWith_norm, pmf_norm]
    congr 1; funext encOut
    congr 2; funext req
    simp only [hpkeBasePhase2Oracle, decHPKEBaseQuery.decode_enc,
      dapQuery_beq_eq_hpkeBaseQuery_beq]
    cases hq : (decDAPReportQuery.decode req.2 ==
      ⟨encOut.1, choice.taskId, choice.metaBits, choice.publicShare,
        aead.encrypt (ks encOut.2 (dapWordInfo labelBits targetRole)).1
          (if bit then choice.share₁ else choice.share₀)
          (dapWordAAD choice.taskId choice.metaBits choice.publicShare)
          (ks encOut.2 (dapWordInfo labelBits targetRole)).2⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
      exact congrArg PMF.pure
        (take_encSilentOption_dapReportOpenFn E ks aead labelBits targetRole hPtLen keys.2 _).symm
    · simp only [↓reduceIte, ProbComp.eval_pure, List.take_nil]

/-- `dapToHpkeBaseAdv` preserves the exact Phase-1 decryption-oracle query bound `q₁`. -/
theorem isQueryBounded_dapToHpkeBaseAdv_choose (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv) {q₁ : ℕ} (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁) :
    ∀ pk, ((dapToHpkeBaseAdv labelBits targetRole pad A).choose pk).IsQueryBounded q₁ := by
  intro pk
  have hInterp :
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (dapQueryToHpkeHandler labelBits targetRole pad))
        (A.choose pk)).IsQueryBounded q₁ :=
    (hQ₁ pk).interpret fun q => by
      cases q with
      | inl n => exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin n)
      | inr req =>
        simpa only [dapQueryToHpkeHandler, map_eq_bind_pure_comp, Function.comp_def,
          Sum.elim_inr, Nat.add_zero] using
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  simpa only [dapToHpkeBaseAdv, Nat.add_zero] using hInterp.bind fun _ => .pure _ 0

/-- **Fixed-Instance Concrete DAP Report Confidentiality Theorem (composing `HPKE.BaseSecurity`):**
for any fixed correct KEM `E`, KDF key schedule `ks`, nonce-based AEAD `aead`, target aggregator
role `targetRole` (Leader or Helper), and two-stage adaptive adversary `A` making at most `q₁`
Phase-1 decryption queries, the DAP report-confidentiality distinguishing advantage is bounded by
twice the KEM-CCA advantage of `dapKemRed`, plus `2 * q₁ * γ`, plus twice the KDF-PRF advantage of
`dapKdfRed`, plus the AEAD-CCA advantage of `dapAeadRed` (a fixed-instance concrete bound matching
`HPKE.hpkeBase_indCca2_adv_le`, not an asymptotic `Negligible` statement). -/
theorem dap_reportConf_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (A : DAPReportConfAdv)
    {q₁ ssLen knCap pad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (dapReportConfExperiment E ks aead labelBits targetRole valid A false)
        (dapReportConfExperiment E ks aead labelBits targetRole valid A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS
            (dapKemRed ks aead labelBits targetRole valid ssLen pad A) false)
          (kemIndCcaExperiment E sampleSS
            (dapKemRed ks aead labelBits targetRole valid ssLen pad A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (dapKdfRed E ks aead labelBits targetRole valid knCap pad A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (dapKdfRed E ks aead labelBits targetRole valid knCap pad A) true) +
        Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN valid
            (dapAeadRed E ks sampleKN aead labelBits targetRole pad A) false)
          (aeadIndCcaExperiment aead sampleKN valid
            (dapAeadRed E ks sampleKN aead labelBits targetRole pad A) true) := by
  simp only [Experiment.advantage,
    eval_dapReportConfExperiment_eq_hpkeBase E ks aead labelBits targetRole valid hPtLen A]
  exact hpkeBase_indCca2_adv_le E hCorr sampleSS sampleKN ks aead valid
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    (isQueryBounded_dapToHpkeBaseAdv_choose labelBits targetRole pad A hQ₁)
    hEncGuess hSSLen hKnCap hKnSupp hPtLen

/-! ### 2. Efficiency and Realizability Helpers for DAP Report-Confidentiality Reductions -/

private theorem isOraclePPTOn_dapQueryToHpkeHandler
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) :
    IsOraclePPTOn (encProd encUnit encBits) encBits
      (dapQueryToHpkeHandler labelBits targetRole pad) := by
  unfold dapQueryToHpkeHandler
  realize_ppt [dapWordInfo, dapWordAAD]

/-- Dynamic-input oracle-PPT helper for `(dapToHpkeBaseAdv ...).choose` (bounds runtime
polynomially in `pk` while holding fixed `labelBits`, `targetRole`, `pad`, and `A` constant). -/
theorem isOraclePPTOn_dapToHpkeBaseAdv_choose (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose) :
    IsOraclePPTOn encBits encHPKEBaseChoice
      (dapToHpkeBaseAdv labelBits targetRole pad A).choose := by
  have hHandler := isOraclePPTOn_dapQueryToHpkeHandler labelBits targetRole pad
  have hInterp : IsOraclePPTOn encBits encDAPReportChoice
      (fun pk => OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (dapQueryToHpkeHandler labelBits targetRole pad))
        (A.choose pk)) :=
    hChoose.interpret_preprocess_open (operationEncoding := encUnit) (prepare := id)
      (by realize_ppt)
      (hHandler.preprocess (prepare := Prod.snd)
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold dapToHpkeBaseAdv
  dsimp only
  realize_ppt [dapWordInfo, dapWordAAD]

/-- Dynamic-input oracle-PPT helper for `(dapToHpkeBaseAdv ...).guess` (bounds runtime
polynomially in `(state, encStar, ctStar)` while holding fixed `labelBits`, `targetRole`, `pad`,
and `A` constant). -/
theorem isOraclePPTOn_dapToHpkeBaseAdv_guess (labelBits : List Bool) (targetRole : Role)
    (pad : ℕ) (A : DAPReportConfAdv)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapToHpkeBaseAdv labelBits targetRole pad A).guess p.1 p.2.1 p.2.2) := by
  have hHandler := isOraclePPTOn_dapQueryToHpkeHandler labelBits targetRole pad
  exact hGuess.interpret_preprocess_open (operationEncoding := encUnit) (prepare := id)
    (by realize_ppt)
    (hHandler.preprocess (prepare := Prod.snd)
      (by dsimp only [encStatelessHandlerCall]; realize_ppt))

/-- Dynamic-input oracle-PPT helper for `dapKemRed` (bounds runtime polynomially in the KEM
challenge while holding fixed `ks`, `aead`, `labelBits`, `targetRole`, `valid`, `ssLen`, `pad`,
and `A` constant). -/
theorem isOraclePPTOn_dapKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (ssLen pad : ℕ) (A : DAPReportConfAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encKEMChallengeBits encBool
      (dapKemRed ks aead labelBits targetRole valid ssLen pad A) :=
  isOraclePPTOn_hpkeBaseKemRed ks aead valid ssLen (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKs hEnc hDec hValid
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-- Fixed-instance finite-time fair-coin realizability helper for `dapKdfRed`: falls short of a
uniform security-parameter PPT certificate because the singleton domain `encUnit` collapses the
polynomial step bound to a fixed constant for one frozen instance (delegates to
`HPKE.isOraclePPTOn_hpkeBaseKdfRed`; tracked in `#18408` / `#5293`). -/
theorem isOraclePPTOn_dapKdfRed_fixedInstance
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (valid : List Bool → List Bool → Bool) (knCap pad : ℕ) (A : DAPReportConfAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool
      (fun _ => dapKdfRed E ks aead labelBits targetRole valid knCap pad A) :=
  isOraclePPTOn_hpkeBaseKdfRed E ks aead valid knCap (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKeyGen hEncaps hDecaps hKs hEnc hDec hValid
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-- Fixed-instance finite-time fair-coin realizability helper for `(dapAeadRed ...).choose`: falls
short of a uniform security-parameter PPT certificate because the singleton domain `encUnit`
collapses the polynomial step bound to a fixed constant for one frozen instance (delegates to
`HPKE.isPPTOn_hpkeBaseAeadRed_choose`; tracked in `#18408` / `#5293`). -/
theorem isPPTOn_dapAeadRed_choose_fixedInstance
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pad : ℕ) (A : DAPReportConfAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encDAPReportChoice A.choose) :
    IsPPTOn encUnit encAEADChoice
      (fun _ => (dapAeadRed E ks sampleKN aead labelBits targetRole pad A).choose) :=
  isPPTOn_hpkeBaseAeadRed_choose E ks sampleKN aead pad
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    hKeyGen hEncaps hDecaps hKs hDec
    (isOraclePPTOn_dapToHpkeBaseAdv_choose labelBits targetRole pad A hChoose)

/-- Dynamic-input oracle-PPT helper for `(dapAeadRed ...).guess` (bounds runtime polynomially in
`(state, ct)` while holding fixed `E`, `ks`, `sampleKN`, `aead`, `labelBits`, `targetRole`, `knCap`,
`pad`, and `A` constant). -/
theorem isOraclePPTOn_dapAeadRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) {knCap : ℕ} (pad : ℕ) (A : DAPReportConfAdv)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (dapAeadRed E ks sampleKN aead labelBits targetRole pad A).guess p.1 p.2) :=
  isOraclePPTOn_hpkeBaseAeadRed_guess E ks sampleKN aead pad
    (dapToHpkeBaseAdv labelBits targetRole pad A)
    hDecaps hKs hSampleKN hKnSupp hDec
    (isOraclePPTOn_dapToHpkeBaseAdv_guess labelBits targetRole pad A hGuess)

/-! ### 3. Multi-Report HPKE Honest-Share Hybrid with Certified 0-Query Reduction -/

/-- Word-level payload describing one report's honest-aggregator share to be HPKE-encrypted under
the honest aggregator's public key. -/
@[ext]
structure DAPEncryptedPayload where
  /-- Task identifier bound into `InputShareAad`. -/
  taskId : List Bool
  /-- Serialized `ReportMetadata` bound into `InputShareAad`. -/
  metaBits : List Bool
  /-- Serialized VDAF public share bound into `InputShareAad`. -/
  pubShareBits : List Bool
  /-- Serialized honest-aggregator VDAF input share. -/
  honestShareBits : List Bool
  deriving DecidableEq

private def defaultDAPEncryptedPayload : DAPEncryptedPayload :=
  ⟨[], [], [], []⟩

/-- Framed bit-string encoding and total decoder of `DAPEncryptedPayload`. -/
dec_structure encDAPEncryptedPayload decDAPEncryptedPayload : DAPEncryptedPayload where
  taskId : Decoder.bits, metaBits : Decoder.bits,
  pubShareBits : Decoder.bits, honestShareBits : Decoder.bits

@[ext]
private structure DAPMultiReportState where
  pkHon : List Bool
  viewBits : List Bool
  prefCts : List (List Bool × List Bool)
  suffCts : List (List Bool × List Bool)
  deriving DecidableEq

private abbrev decCtList : Decoder (encList (encProd encBits encBits)) :=
  Decoder.list (Decoder.pair Decoder.bits Decoder.bits)

private dec_structure encDAPMultiReportState decDAPMultiReportState : DAPMultiReportState where
  pkHon : Decoder.bits, viewBits : Decoder.bits,
  prefCts : decCtList, suffCts : decCtList

/-- Canonical word encoding of the complete DAP multi-report adversary view
`(pkHon, viewBits, encryptedHonestShares)`. -/
abbrev encDAPMultiReportView :
    (List Bool × List Bool × List (List Bool × List Bool)) ↪ List Bool :=
  encProd encBits (encProd encBits (encList (encProd encBits encBits)))

/-- Framed encoding of a DAP transcript output `(viewBits, encryptedPayloads)`. -/
abbrev encDAPTranscriptOut : (List Bool × List DAPEncryptedPayload) ↪ List Bool :=
  encProd encBits (encList encDAPEncryptedPayload)

/-- Framed input encoding `((param, idx), pkHon)` for `isOraclePPTOn_dapMultiReportHpkeRed_choose`,
with unary report index `idx` and raw bit-string `pkHon`. -/
abbrev encDAPMultiReportChooseInput {Param : Type} (encParam : Param ↪ List Bool) :
    ((Param × ℕ) × List Bool) ↪ List Bool :=
  encProd (encProd encParam encUnary) encBits

/-- Encrypt one report's honest-aggregator share (or `dummyShare` when `useDummy = true`) under
`pkHon` with `(dapWordInfo labelBits targetRole, dapWordAAD p.taskId p.metaBits p.pubShareBits)`. -/
@[expose] def dapEncryptOnePayload
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool) (useDummy : Bool)
    (pkHon : List Bool) (p : DAPEncryptedPayload) : ProbComp (List Bool × List Bool) := do
  let encOut ← E.encaps pkHon
  let kn := ks encOut.2 (dapWordInfo labelBits targetRole)
  let aad := dapWordAAD p.taskId p.metaBits p.pubShareBits
  let pt := if useDummy then dummyShare else p.honestShareBits
  pure (encOut.1, aead.encrypt kn.1 pt aad kn.2)

/-- Encrypt a list of `DAPEncryptedPayload`s with real honest-aggregator shares. -/
@[expose] def dapEncryptPayloads
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (pkHon : List Bool)
    (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) :=
  payloads.mapM (dapEncryptOnePayload E ks aead labelBits targetRole [] false pkHon)

/-- Encrypt a list of `DAPEncryptedPayload`s replacing every honest share with `dummyShare`. -/
@[expose] def dapEncryptPayloadsDummy
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool)
    (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) :=
  payloads.mapM (dapEncryptOnePayload E ks aead labelBits targetRole dummyShare true pkHon)

private def dapEncryptPayloadsHybrid
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool)
    (idx : ℕ) (payloads : List DAPEncryptedPayload) : ProbComp (List (List Bool × List Bool)) := do
  let prefCts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
    (payloads.take idx)
  let suffCts ← dapEncryptPayloads E ks aead labelBits targetRole pkHon (payloads.drop idx)
  pure (prefCts ++ suffCts)

/-- Real multi-report DAP wire view: sample honest aggregator's HPKE keypair, sample the VDAF
transcript & honest payloads via `sampleTranscript`, and encrypt every honest share under `pkHon`.
-/
@[expose] def dapMultiReportView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloads E ks aead labelBits targetRole keys.1 tr.2
  pure (keys.1, tr.1, cts)

/-- Dummy-ciphertext multi-report DAP view: identical to `dapMultiReportView`, except every
honest-aggregator HPKE ciphertext encrypts `dummyShare` instead of `p.honestShareBits`. -/
@[expose] def dapMultiReportDummyView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare keys.1 tr.2
  pure (keys.1, tr.1, cts)

private def dapMultiReportHybridView
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ) :
    ProbComp (List Bool × List Bool × List (List Bool × List Bool)) := do
  let keys ← E.keyGen
  let tr ← sampleTranscript
  let cts ← dapEncryptPayloadsHybrid E ks aead labelBits targetRole dummyShare keys.1 idx tr.2
  pure (keys.1, tr.1, cts)

/-- **Explicit 0-query HPKE report-confidentiality reduction for multi-report DAP:** at hop index
`idx`, encrypts reports `< idx` as `dummyShare`, embeds the `dapReportConfExperiment` challenge
ciphertext at report `idx`, and encrypts reports `> idx` with their real honest shares. -/
def dapMultiReportHpkeRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    DAPReportConfAdv where
  choose pkHon := ProbOracleComp.sample do
    let tr ← sampleTranscript
    let prefCts ← dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
      (tr.2.take idx)
    let suffCts ← dapEncryptPayloads E ks aead labelBits targetRole pkHon (tr.2.drop (idx + 1))
    let cur := tr.2.getD idx defaultDAPEncryptedPayload
    let st := encDAPMultiReportState ⟨pkHon, tr.1, prefCts, suffCts⟩
    pure ⟨cur.honestShareBits, dummyShare, cur.taskId, cur.metaBits, cur.pubShareBits, st⟩
  guess state encStar ctStar := ProbOracleComp.sample do
    let st := decDAPMultiReportState.decode state
    D (st.pkHon, st.viewBits, st.prefCts ++ (encStar, ctStar) :: st.suffCts)

/-- `dapMultiReportHpkeRed` makes `0` Phase-1 decryption-oracle queries (`q₁ = 0`). -/
theorem isQueryBounded_dapMultiReportHpkeRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
    ∀ pk, ((dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx
      D).choose pk).IsQueryBounded 0 :=
  fun _ => ProbOracleComp.IsQueryBounded.sample _

private theorem isPPTOn_dapEncryptOnePayload
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool) (useDummy : Bool)
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits) :
    IsPPTOn (encProd encBits encDAPEncryptedPayload) (encProd encBits encBits)
      (fun p =>
        dapEncryptOnePayload E ks aead labelBits targetRole dummyShare useDummy p.1 p.2) := by
  unfold dapEncryptOnePayload
  realize_ppt [dapWordInfo, dapWordAAD]

/-- **Uniform oracle-PPT certificate for `(dapMultiReportHpkeRed ...).choose`** over a scaling
transcript parameter `param : Param` (e.g., `(uploads, batchPlan)`), unary report index `idx`, and
honest public key `pkHon`, holding fixed protocol suite parameters
`(E, ks, aead, labelBits, targetRole, dummyShare)` constant. -/
theorem isOraclePPTOn_dapMultiReportHpkeRed_choose
    {Param : Type} (encParam : Param ↪ List Bool)
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : Param → ProbComp (List Bool × List DAPEncryptedPayload))
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hSample : IsPPTOn encParam encDAPTranscriptOut sampleTranscript) :
    IsOraclePPTOn (encDAPMultiReportChooseInput encParam) encDAPReportChoice
      (fun p => (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare
        (sampleTranscript p.1.1) p.1.2 D).choose p.2) := by
  have hOneD := isPPTOn_dapEncryptOnePayload E ks aead labelBits targetRole dummyShare true
    hEncaps hKs hEnc
  have hOneR := isPPTOn_dapEncryptOnePayload E ks aead labelBits targetRole [] false
    hEncaps hKs hEnc
  have hPref : IsPPTOn (encProd (encProd encBits encUnary) (encList encDAPEncryptedPayload))
      (encList (encProd encBits encBits))
      (fun p => dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare p.1.1
        (p.2.take p.1.2)) :=
    IsPPTOn.mapMWith
      (input := encProd (encProd encBits encUnary) (encList encDAPEncryptedPayload))
      (element := encDAPEncryptedPayload)
      (list := fun p => p.2.take p.1.2)
      (hOneD.preprocess
        (input := encProd (encProd (encProd encBits encUnary) (encList encDAPEncryptedPayload))
          encDAPEncryptedPayload)
        (prepare := fun p => (p.1.1.1, p.2)) (by realize_ppt))
      (by realize_ppt)
  have hSuff : IsPPTOn (encProd (encProd encBits encUnary) (encList encDAPEncryptedPayload))
      (encList (encProd encBits encBits))
      (fun p => dapEncryptPayloads E ks aead labelBits targetRole p.1.1
        (p.2.drop (p.1.2 + 1))) :=
    IsPPTOn.mapMWith
      (input := encProd (encProd encBits encUnary) (encList encDAPEncryptedPayload))
      (element := encDAPEncryptedPayload)
      (list := fun p => p.2.drop (p.1.2 + 1))
      (hOneR.preprocess
        (input := encProd (encProd (encProd encBits encUnary) (encList encDAPEncryptedPayload))
          encDAPEncryptedPayload)
        (prepare := fun p => (p.1.1.1, p.2)) (by realize_ppt))
      (by realize_ppt)
  unfold dapMultiReportHpkeRed
  dsimp only
  realize_ppt [defaultDAPEncryptedPayload]

/-- Dynamic-input oracle-PPT certificate for `(dapMultiReportHpkeRed ...).guess` (bounds runtime
polynomially in `(state, encStar, ctStar)` given `hD`). -/
theorem isOraclePPTOn_dapMultiReportHpkeRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload)) (idx : ℕ)
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (hD : IsPPTOn encDAPMultiReportView encBool D) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
        idx D).guess p.1 p.2.1 p.2.2) := by
  unfold dapMultiReportHpkeRed
  dsimp only
  realize_ppt

private theorem eval_mapM_append {α β : Type} (f : α → ProbComp β) :
    ∀ (xs ys : List α),
      ProbComp.eval ((xs ++ ys).mapM f) =
        ProbComp.eval (do let a ← xs.mapM f; let b ← ys.mapM f; pure (a ++ b))
  | [], ys => by simp [pmf_norm]
  | x :: xs, ys => by
    simp only [List.cons_append, List.mapM_cons, pmf_norm, eval_mapM_append f xs ys, PMF.bind_bind]

private theorem eval_dapMultiReportHpkeRed_step
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (valid : List Bool → List Bool → Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload))
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    {N : ℕ} (idx : ℕ) (hidx : idx < N)
    (hLen : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, tr.2.length = N)
    (hValid : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, ∀ p ∈ tr.2,
      valid p.honestShareBits dummyShare = true) (bit : Bool) :
    ProbComp.eval (dapReportConfExperiment E ks aead labelBits targetRole valid
        (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript idx D)
        bit) =
      ProbComp.eval (dapMultiReportHybridView E ks aead labelBits targetRole dummyShare
        sampleTranscript (if bit then idx + 1 else idx) >>= D) := by
  simp only [dapReportConfExperiment, dapMultiReportHpkeRed, dapMultiReportHybridView,
    dapEncryptPayloadsHybrid, runWith_norm, pmf_norm, decDAPMultiReportState.decode_enc]
  congr 1; funext keys
  refine PMF.bind_congr_on_support _ _ _ fun tr htr => ?_
  have hlt : idx < tr.2.length := (hLen tr htr).symm ▸ hidx
  have hcurMem : tr.2.getD idx defaultDAPEncryptedPayload ∈ tr.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hval : valid (tr.2.getD idx defaultDAPEncryptedPayload).honestShareBits dummyShare = true :=
    hValid tr htr _ hcurMem
  have htakeSucc : tr.2.take (idx + 1) =
      tr.2.take idx ++ [tr.2.getD idx defaultDAPEncryptedPayload] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hdropEq : tr.2.drop idx =
      tr.2.getD idx defaultDAPEncryptedPayload :: tr.2.drop (idx + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.drop_eq_getElem_cons hlt
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, hval, dapEncryptPayloads, dapEncryptPayloadsDummy,
      hdropEq, List.mapM_cons, dapEncryptOnePayload, runWith_norm, pmf_norm]
    congr 1; funext prefCts
    pmf_swap
  · simp only [↓reduceIte, hval, dapEncryptPayloads, dapEncryptPayloadsDummy, htakeSucc,
      eval_mapM_append, List.mapM_cons, List.mapM_nil, dapEncryptOnePayload, runWith_norm,
      pmf_norm]
    congr 1; funext prefCts
    pmf_swap with encOut suffCts
    simp only [List.append_assoc, List.singleton_append]

/-- **Certified Multi-Report HPKE Honest-Share Hybrid Theorem:** replacing every honest-aggregator
HPKE ciphertext across `N` reports with an encryption of `dummyShare` shifts any distinguisher
`D`'s acceptance probability by at most the sum over `idx : Fin N` of the single-report DAP
confidentiality advantages of the 0-query certified reduction `dapMultiReportHpkeRed`. -/
theorem dap_multiReport_hpke_hybrid_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (valid : List Bool → List Bool → Bool)
    (sampleTranscript : ProbComp (List Bool × List DAPEncryptedPayload))
    (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool)
    (N : ℕ)
    (hLen : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, tr.2.length = N)
    (hValid : ∀ tr ∈ (ProbComp.eval sampleTranscript).support, ∀ p ∈ tr.2,
      valid p.honestShareBits dummyShare = true) :
    Game.advantage
        (ProbComp.eval (dapMultiReportView E ks aead labelBits targetRole sampleTranscript >>= D))
        (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
          sampleTranscript >>= D)) ≤
      ∑ idx : Fin N,
        Experiment.advantage
          (dapReportConfExperiment E ks aead labelBits targetRole valid
            (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
              idx.val D) false)
          (dapReportConfExperiment E ks aead labelBits targetRole valid
            (dapMultiReportHpkeRed E ks aead labelBits targetRole dummyShare sampleTranscript
              idx.val D) true) := by
  let H : ℕ → Game := fun k =>
    ProbComp.eval (dapMultiReportHybridView E ks aead labelBits targetRole dummyShare
      sampleTranscript k >>= D)
  have h0 : H 0 = ProbComp.eval
      (dapMultiReportView E ks aead labelBits targetRole sampleTranscript >>= D) := by
    simp only [H, dapMultiReportHybridView, dapMultiReportView, dapEncryptPayloadsHybrid,
      dapEncryptPayloadsDummy, List.take_zero, List.drop_zero, List.mapM_nil, pmf_norm,
      List.nil_append]
  have hN : H N = ProbComp.eval
      (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        sampleTranscript >>= D) := by
    simp only [H, dapMultiReportHybridView, dapMultiReportDummyView, dapEncryptPayloadsHybrid,
      dapEncryptPayloads, pmf_norm]
    congr 1; funext keys
    refine PMF.bind_congr_on_support _ _ _ fun tr htr => ?_
    have hlt : tr.2.length ≤ N := (hLen tr htr).le
    simp only [List.take_of_length_le hlt, List.drop_of_length_le hlt, List.mapM_nil, pmf_norm,
      List.append_nil]
  rw [← h0, ← hN]
  refine (Game.advantage_hybrid_le_sum H N).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun idx _ => ?_
  simp only [Experiment.advantage,
    eval_dapMultiReportHpkeRed_step E ks aead labelBits targetRole dummyShare valid
      sampleTranscript D idx.val idx.isLt hLen hValid,
    Bool.false_eq_true, ↓reduceIte]
  exact le_rfl

/-! ### 4. Anti-Replay Batch Isolation & End-to-End DAP Single-Corrupt-Aggregator Privacy -/

/-- A client report inside a DAP batch combining its public anti-replay `reportId`, timestamp,
serialized `ReportMetadata`, private VDAF measurement, and VDAF nonce. -/
structure DAPBatchReport (Measurement Nonce : Type) where
  /-- Unique per-report anti-replay identifier (`ReportMetadata.report_id`). -/
  reportId : List Byte
  /-- Client upload timestamp (`ReportMetadata.time`). -/
  time : ℕ
  /-- Serialized `ReportMetadata` bytes (encoded as bits) bound into HPKE AAD. -/
  metaBits : List Bool
  /-- Client's private VDAF measurement. -/
  measurement : Measurement
  /-- Public VDAF per-report nonce. -/
  nonce : Nonce

private def toVdafReport {Measurement Nonce : Type}
    (r : DAPBatchReport Measurement Nonce) : VDAF.Report Measurement Nonce :=
  ⟨r.measurement, r.nonce⟩

/-- Resolve a batch's selected `reportId` list against the shared client upload pool `uploads`. -/
@[expose] def dapResolveBatch {Measurement Nonce : Type}
    (uploads : List (DAPBatchReport Measurement Nonce)) (ids : List (List Byte)) :
    List (DAPBatchReport Measurement Nonce) :=
  ids.filterMap fun rid => uploads.find? fun r => r.reportId == rid

/-- Filter `uploads` to those reports whose `reportId` is not selected by any batch in `batchPlan`.
-/
@[expose] def dapUncollectedReports {Measurement Nonce AggParam : Type}
    (uploads : List (DAPBatchReport Measurement Nonce))
    (batchPlan : List (AggParam × List (List Byte))) :
    List (DAPBatchReport Measurement Nonce) :=
  let collectedIds := (batchPlan.map Prod.snd).flatten
  uploads.filter fun r => !collectedIds.contains r.reportId

/-- Coalition `I`'s upload-time view of an uncollected DAP report (broadcast public share and the
corrupted aggregators' plaintext input shares, without preparation rounds or aggregate shares). -/
structure DAPUploadView (PublicShare InputShare : Type) (I : Finset (Fin 2)) where
  /-- Broadcast VDAF public share of the uploaded report. -/
  publicShare : PublicShare
  /-- Private input shares received by the corrupted aggregators in `I`. -/
  inputShares : (j : I) → InputShare

noncomputable section TranscriptEncodings

variable {Measurement AggParam VerifyKey Nonce PublicShare InputShare
  PrepShare PrepMessage OutShare AggShare : Type}
variable {I : Finset (Fin 2)}

/-- Framed bit-string encoding of `DAPBatchReport` as `(reportId, (time, (metaBits,
(measurement, nonce))))` using big-endian `encByteList` for `reportId` and binary `encNat` for
`time`. -/
enc_structure encDAPBatchReport (encMeas : Measurement ↪ List Bool)
    (encNonce : Nonce ↪ List Bool) : DAPBatchReport Measurement Nonce where
  reportId : encByteList,
  time : encNat,
  metaBits : encBits,
  measurement : encMeas,
  nonce : encNonce

/-- Framed bit-string encoding of `DAPUploadView` as `(publicShare, inputShares)` with `encPi`
over the static coalition `I`. -/
enc_structure encDAPUploadView (encPub : PublicShare ↪ List Bool)
    (encInShare : InputShare ↪ List Bool) : DAPUploadView PublicShare InputShare I where
  publicShare : encPub,
  inputShares : (encPi (Index := I) encInShare)

/-- Framed bit-string encoding of `VDAF.ShardOutput` (`s = 2`) as `(publicShare, inputShares)`. -/
enc_structure encVDAFShardOutput (encPub : PublicShare ↪ List Bool)
    (encInShare : InputShare ↪ List Bool) : VDAF.ShardOutput PublicShare InputShare 2 where
  publicShare : encPub,
  inputShares : (encPi (Index := Fin 2) encInShare)

/-- Framed bit-string encoding of `VDAF.PrepRound` (`s = 2`) as `(shares, message)`. -/
enc_structure encVDAFPrepRound (encPrepShare : PrepShare ↪ List Bool)
    (encPrepMsg : PrepMessage ↪ List Bool) : VDAF.PrepRound PrepShare PrepMessage 2 where
  shares : (encPi (Index := Fin 2) (encOption encPrepShare)),
  message : (encOption encPrepMsg)

/-- Framed bit-string encoding of `VDAF.PrepTranscript` (`s = 2`) as `(rounds, outShares)`. -/
enc_structure encVDAFPrepTranscript (encPrepShare : PrepShare ↪ List Bool)
    (encPrepMsg : PrepMessage ↪ List Bool) (encOutShare : OutShare ↪ List Bool) :
    VDAF.PrepTranscript PrepShare PrepMessage OutShare 2 where
  rounds : (encList (encVDAFPrepRound encPrepShare encPrepMsg)),
  outShares : (encPi (Index := Fin 2) (encOption encOutShare))

/-- Framed bit-string encoding of `VDAF.ReportCoalitionView` (`s = 2`) as
`(publicShare, (inputShares, prepRounds))`. -/
enc_structure encVDAFReportCoalitionView (encPub : PublicShare ↪ List Bool)
    (encInShare : InputShare ↪ List Bool) (encPrepShare : PrepShare ↪ List Bool)
    (encPrepMsg : PrepMessage ↪ List Bool) :
    VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I where
  publicShare : encPub,
  inputShares : (encPi (Index := I) encInShare),
  prepRounds : (encList (encVDAFPrepRound encPrepShare encPrepMsg))

/-- Framed bit-string encoding of `VDAF.BatchCoalitionView` (`s = 2`) as
`(verifyKey, (reportViews, aggShares))`. -/
enc_structure encVDAFBatchCoalitionView (encVK : VerifyKey ↪ List Bool)
    (encPub : PublicShare ↪ List Bool) (encInShare : InputShare ↪ List Bool)
    (encPrepShare : PrepShare ↪ List Bool) (encPrepMsg : PrepMessage ↪ List Bool)
    (encAggShare : AggShare ↪ List Bool) :
    VDAF.BatchCoalitionView VerifyKey PublicShare InputShare PrepShare PrepMessage AggShare 2 I
      where
  verifyKey : encVK,
  reportViews :
    (encList (encVDAFReportCoalitionView (I := I) encPub encInShare encPrepShare encPrepMsg)),
  aggShares : (encPi (Index := Fin 2) encAggShare)

/-- Framed encoding of one `batchPlan` entry `(aggParam, reportIds)`. -/
abbrev encDAPBatchPlanEntry (encAggParam : AggParam ↪ List Bool) :
    (AggParam × List (List Byte)) ↪ List Bool :=
  encProd encAggParam (encList encByteList)

/-- Framed encoding of `(uploads, batchPlan)` for `dapSingleUploadMultiBatchTranscript`. -/
abbrev encDAPSingleUploadInput (encMeas : Measurement ↪ List Bool) (encNonce : Nonce ↪ List Bool)
    (encAggParam : AggParam ↪ List Bool) :
    (List (DAPBatchReport Measurement Nonce) × List (AggParam × List (List Byte))) ↪ List Bool :=
  encProd (encList (encDAPBatchReport encMeas encNonce))
    (encList (encDAPBatchPlanEntry encAggParam))

/-- Framed encoding of `VDAF.runPrep`'s 5-argument tuple
`((((vk, aggParam), nonce), publicShare), inputShares)`. -/
abbrev encVDAFRunPrepInput (encVK : VerifyKey ↪ List Bool) (encAggParam : AggParam ↪ List Bool)
    (encNonce : Nonce ↪ List Bool) (encPub : PublicShare ↪ List Bool)
    (encInShare : InputShare ↪ List Bool) :
    ((((VerifyKey × AggParam) × Nonce) × PublicShare) × (Fin 2 → InputShare)) ↪ List Bool :=
  encProd (encProd (encProd (encProd encVK encAggParam) encNonce) encPub) (encPi encInShare)

end TranscriptEncodings

/-- **Anti-Replay Batch-Isolation Property:** when a collection of DAP batches satisfies
`BatchCollectionValid minBatchSize` (as enforced by `acceptBatch_implies_valid` and
`acceptBatch_preserves_valid` in `DAP.Spec`), (1) every batch has at least `minBatchSize`
reports, (2) no report ID is replayed within a batch (blocking Sybil replay), and (3) distinct
batches share zero report IDs (blocking cross-batch overlap subtraction). -/
theorem dap_batchCollectionValid_no_cross_batch_overlap {Measurement Nonce : Type}
    (minBatchSize : ℕ) (batches : List (List (DAPBatchReport Measurement Nonce)))
    (hvalid : BatchCollectionValid minBatchSize
      (batches.map (List.map DAPBatchReport.reportId))) :
    (∀ b ∈ batches, minBatchSize ≤ b.length ∧ (b.map DAPBatchReport.reportId).Nodup) ∧
    (∀ (i j : ℕ) (hi : i < batches.length) (hj : j < batches.length), i ≠ j →
      ∀ r₁ ∈ batches[i], ∀ r₂ ∈ batches[j], r₁.reportId ≠ r₂.reportId) := by
  have h1 : ∀ b ∈ batches, minBatchSize ≤ b.length ∧ (b.map DAPBatchReport.reportId).Nodup := by
    intro b hb
    have hmem : b.map DAPBatchReport.reportId ∈
        batches.map (List.map DAPBatchReport.reportId) := List.mem_map_of_mem hb
    obtain ⟨hsz, hnd⟩ := hvalid.1 _ hmem
    simpa only [List.length_map] using And.intro hsz hnd
  refine ⟨h1, ?_⟩
  intro i j hi hj hne r₁ hr₁ r₂ hr₂ heq
  have hpw := List.pairwise_iff_getElem.mp hvalid.2
  have hi' : i < (batches.map (List.map DAPBatchReport.reportId)).length := by simpa using hi
  have hj' : j < (batches.map (List.map DAPBatchReport.reportId)).length := by simpa using hj
  have hm₁ : r₁.reportId ∈ (batches.map (List.map DAPBatchReport.reportId))[i]'hi' := by
    simp only [List.getElem_map]; exact List.mem_map_of_mem hr₁
  have hm₂ : r₂.reportId ∈ (batches.map (List.map DAPBatchReport.reportId))[j]'hj' := by
    simp only [List.getElem_map]; exact List.mem_map_of_mem hr₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpw i j hi' hj' hlt hm₁ (heq ▸ hm₂)
  · exact hpw j i hj' hi' hgt hm₂ (heq.symm ▸ hm₁)

section EndToEndPrivacy

variable {Measurement AggParam VerifyKey Nonce PublicShare InputShare
  PrepState PrepShare PrepMessage OutShare AggShare Aggregate : Type}

/-- Shard and prepare a single batch of `DAPBatchReport`s under a 2-aggregator VDAF `v`,
simultaneously recording the coalition `I`'s `VDAF.BatchPrepTrace` and each report's
`DAPEncryptedPayload` carrying honest aggregator `j₀`'s serialized input share. -/
@[expose] def dapVdafBatchPrepWithHonest
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (DAPBatchReport Measurement Nonce) →
      ProbComp (VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload)
  | [] => pure (⟨[], fun _ => [], true⟩, [])
  | rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let (tailTrace, tailPayloads) ←
        dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk aggParam rest
      let rv : VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin 2 → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tailTrace.outShares j
        | none => tailTrace.outShares j
      let pay : DAPEncryptedPayload :=
        ⟨taskId, rep.metaBits, encodePub sh.publicShare, encodeShare (sh.inputShares j₀)⟩
      pure (⟨rv :: tailTrace.reportViews, outs, tr.allAccepted && tailTrace.allReportsAccepted⟩,
        pay :: tailPayloads)

/-- Build dummy `DAPEncryptedPayload`s solely from a batch's public `ReportCoalitionView`s and
public report metadata (independent of any honest-aggregator input share). -/
@[expose] def dapDummyPayloadsOfBatchView {I : Finset (Fin 2)}
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (batch : List (DAPBatchReport Measurement Nonce))
    (rv : List (VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I)) :
    List DAPEncryptedPayload :=
  (batch.zip rv).map fun p =>
    ⟨taskId, p.1.metaBits, encodePub p.2.publicShare, dummyShare⟩

/-- Build dummy `DAPEncryptedPayload`s solely from uncollected upload views and public report
metadata (independent of any honest-aggregator input share). -/
@[expose] def dapDummyPayloadsOfUploadViews {I : Finset (Fin 2)}
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (uncollected : List (DAPBatchReport Measurement Nonce))
    (uvs : List (DAPUploadView PublicShare InputShare I)) :
    List DAPEncryptedPayload :=
  (uncollected.zip uvs).map fun p =>
    ⟨taskId, p.1.metaBits, encodePub p.2.publicShare, dummyShare⟩

/-- Shard a list of uncollected DAP reports under a 2-aggregator VDAF `v`, simultaneously recording
the coalition `I`'s upload-time `DAPUploadView`s and each report's `DAPEncryptedPayload` carrying
honest aggregator `j₀`'s serialized input share. -/
@[expose] def dapShardUncollectedWithHonest
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) :
    List (DAPBatchReport Measurement Nonce) →
      ProbComp (List (DAPUploadView PublicShare InputShare I) × List DAPEncryptedPayload)
  | [] => pure ([], [])
  | rep :: rest => do
      let sh ← v.shard rep.measurement rep.nonce
      let (tailViews, tailPayloads) ←
        dapShardUncollectedWithHonest v I j₀ taskId encodePub encodeShare rest
      let uv : DAPUploadView PublicShare InputShare I :=
        ⟨sh.publicShare, I.restrict sh.inputShares⟩
      let pay : DAPEncryptedPayload :=
        ⟨taskId, rep.metaBits, encodePub sh.publicShare, encodeShare (sh.inputShares j₀)⟩
      pure (uv :: tailViews, pay :: tailPayloads)

private def dapPrepShardedBatch
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    List (DAPBatchReport Measurement Nonce × VDAF.ShardOutput PublicShare InputShare 2) →
      VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload
  | [] => (⟨[], fun _ => [], true⟩, [])
  | (rep, sh) :: rest =>
      let tr := v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares
      let (tailTrace, tailPayloads) :=
        dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk aggParam rest
      let rv : VDAF.ReportCoalitionView PublicShare InputShare PrepShare PrepMessage 2 I :=
        ⟨sh.publicShare, I.restrict sh.inputShares, tr.rounds⟩
      let outs : Fin 2 → List OutShare := fun j =>
        match tr.outShares j with
        | some out => out :: tailTrace.outShares j
        | none => tailTrace.outShares j
      let pay : DAPEncryptedPayload :=
        ⟨taskId, rep.metaBits, encodePub sh.publicShare, encodeShare (sh.inputShares j₀)⟩
      (⟨rv :: tailTrace.reportViews, outs, tr.allAccepted && tailTrace.allReportsAccepted⟩,
        pay :: tailPayloads)

private def dapUncollectedOfSharded (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (sharded :
      List (DAPBatchReport Measurement Nonce × VDAF.ShardOutput PublicShare InputShare 2)) :
    List (DAPUploadView PublicShare InputShare I) × List DAPEncryptedPayload :=
  (sharded.map fun p => ⟨p.2.publicShare, I.restrict p.2.inputShares⟩,
   sharded.map fun p =>
     ⟨taskId, p.1.metaBits, encodePub p.2.publicShare, encodeShare (p.2.inputShares j₀)⟩)

/-- Real **single-upload**, fresh-per-batch-`verifyKey` multi-batch 2-aggregator DAP transcript
sampler: every client in `uploads` shards its measurement **once** into `tbl`; each batch
`(aggParam, batchIds)` in `batchPlan` samples a fresh per-batch `vk ← v.sampleVerifyKey` (matching
`VDAF.Basic.IsTPrivate` / `VDAF.Prio3`'s per-batch `query_rand`, rather than a task-wide
`verifyKey` shared across batches; gap with `VDAF.BatchCoalitionView.verifyKey` tracked in
`#18410`) and prepares the already-uploaded shares selected by `batchIds`; and every uncollected
report in `dapUncollectedReports uploads batchPlan` exposes its `DAPUploadView` (`publicShare` and
`I.restrict inputShares`) together with its encrypted honest-aggregator share (`j₀`). -/
def dapSingleUploadMultiBatchTranscript
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    (uploads : List (DAPBatchReport Measurement Nonce))
    (batchPlan : List (AggParam × List (List Byte))) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let tbl ← uploads.mapM fun r => do
    let sh ← v.shard r.measurement r.nonce
    pure (r.reportId, (r, sh))
  let res ← batchPlan.mapM fun bp => do
    let vk ← v.sampleVerifyKey
    let sharded := bp.2.filterMap fun rid => tbl.lookup rid
    let (trace, payloads) :=
      dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk bp.1 sharded
    let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I :=
      ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
    pure (bv, payloads)
  let uncollectedIds := (dapUncollectedReports uploads batchPlan).map DAPBatchReport.reportId
  let (uViews, uPayloads) := dapUncollectedOfSharded I j₀ taskId encodePub encodeShare
    (uncollectedIds.filterMap fun rid => tbl.lookup rid)
  pure (encodeView (res.map Prod.fst) uViews, (res.map Prod.snd).flatten ++ uPayloads)

private lemma dapPrepShardedBatch_eq
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (vk : VerifyKey) (aggParam : AggParam) :
    ∀ sharded : List (DAPBatchReport Measurement Nonce × VDAF.ShardOutput PublicShare InputShare 2),
      (dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk aggParam sharded).1.reportViews =
        (sharded.map fun p =>
          ⟨p.2.publicShare, I.restrict p.2.inputShares,
            (v.runPrep vk aggParam p.1.nonce p.2.publicShare p.2.inputShares).rounds⟩) ∧
      (∀ j, (dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk aggParam
          sharded).1.outShares j =
        sharded.flatMap fun p =>
          ((v.runPrep vk aggParam p.1.nonce p.2.publicShare p.2.inputShares).outShares j).elim
            [] (fun out => [out])) ∧
      (dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk aggParam sharded).2 =
        sharded.map fun p =>
          ⟨taskId, p.1.metaBits, encodePub p.2.publicShare, encodeShare (p.2.inputShares j₀)⟩
  | [] => ⟨rfl, fun _ => rfl, rfl⟩
  | (rep, sh) :: rest => by
    obtain ⟨hrv, hout, hpay⟩ :=
      dapPrepShardedBatch_eq v I j₀ taskId encodePub encodeShare vk aggParam rest
    refine ⟨by simp [dapPrepShardedBatch, hrv], fun j => ?_, by simp [dapPrepShardedBatch, hpay]⟩
    simp only [dapPrepShardedBatch, List.flatMap_cons, ← hout j]
    cases (v.runPrep vk aggParam rep.nonce sh.publicShare sh.inputShares).outShares j <;> rfl

/-- **Uniform strict-PPT certificate for `dapSingleUploadMultiBatchTranscript`** over scaling
encoded `(uploads, batchPlan)` under fair-coin PPT / polynomial-time hypotheses on the 2-aggregator
VDAF `v` and serialization maps `(encodePub, encodeShare, encodeView)`. Discharges the `hSample`
premise of `isOraclePPTOn_dapMultiReportHpkeRed_choose` for fair-coin 2-aggregator VDAFs. -/
theorem isPPTOn_dapSingleUploadMultiBatchTranscript
    (encMeas : Measurement ↪ List Bool) (encAggParam : AggParam ↪ List Bool)
    (encVK : VerifyKey ↪ List Bool) (encNonce : Nonce ↪ List Bool)
    (encPub : PublicShare ↪ List Bool) (encInShare : InputShare ↪ List Bool)
    (encPrepShare : PrepShare ↪ List Bool) (encPrepMsg : PrepMessage ↪ List Bool)
    (encOutShare : OutShare ↪ List Bool) (encAggShare : AggShare ↪ List Bool)
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    (hSampleVK : IsPPTOn encUnit encVK (fun _ => v.sampleVerifyKey))
    (hShard : IsPPTOn (encProd encMeas encNonce) (encVDAFShardOutput encPub encInShare)
      (fun p => v.shard p.1 p.2))
    (hRunPrep : ComputableInPolyTime
      (fun p => v.runPrep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encVDAFRunPrepInput encVK encAggParam encNonce encPub encInShare)
      (encVDAFPrepTranscript encPrepShare encPrepMsg encOutShare))
    (hAgg : ComputableInPolyTime (fun p : AggParam × List OutShare => v.aggregate p.1 p.2)
      (encProd encAggParam (encList encOutShare)) encAggShare)
    (hEncPub : ComputableInPolyTime encodePub encPub encBits)
    (hEncShare : ComputableInPolyTime encodeShare encInShare encBits)
    (hEncView : ComputableInPolyTime (fun p => encodeView p.1 p.2)
      (encProd
        (encList (encVDAFBatchCoalitionView encVK encPub encInShare encPrepShare encPrepMsg
          encAggShare))
        (encList (encDAPUploadView encPub encInShare)))
      encBits) :
    IsPPTOn (encDAPSingleUploadInput encMeas encNonce encAggParam) encDAPTranscriptOut
      (fun p => dapSingleUploadMultiBatchTranscript v I j₀ taskId encodePub encodeShare
        encodeView p.1 p.2) := by
  let RepSh := DAPBatchReport Measurement Nonce × VDAF.ShardOutput PublicShare InputShare 2
  let In := (VerifyKey × AggParam) × List RepSh
  let BV :=
    VDAF.BatchCoalitionView VerifyKey PublicShare InputShare PrepShare PrepMessage AggShare 2 I
  let encRep := encDAPBatchReport encMeas encNonce
  let encRepSh := encProd encRep (encVDAFShardOutput encPub encInShare)
  let encTbl := encList (encProd encByteList encRepSh)
  let encBV := encVDAFBatchCoalitionView (I := I) encVK encPub encInShare encPrepShare encPrepMsg
    encAggShare
  let encIn := encProd (encProd encVK encAggParam) (encList encRepSh)
  let encOut := encProd encBV (encList encDAPEncryptedPayload)
  let encUp := encDAPSingleUploadInput encMeas encNonce encAggParam
  let outsOf (p : In) (j : Fin 2) := p.2.flatMap fun q =>
    ((v.runPrep p.1.1 p.1.2 q.1.nonce q.2.publicShare q.2.inputShares).outShares j).elim [] ([·])
  have hTbl : IsPPTOn (encList encRep) encTbl (fun uploads => uploads.mapM fun r => do
      let sh ← v.shard r.measurement r.nonce
      pure (r.reportId, (r, sh))) := IsPPTOn.mapM (by realize_ppt)
  have hLookup : ComputableInPolyTime (fun p : List (List Byte × RepSh) × List (List Byte) =>
      p.2.filterMap fun rid => p.1.lookup rid) (encProd encTbl (encList encByteList))
      (encList encRepSh) := by
    simp only [Cslib.ForMathlib.List.filterMap_eq_flatMap]
    realize_ppt
  have hRestrict : ComputableInPolyTime (fun s : Fin 2 → InputShare => I.restrict s)
      (encPi encInShare) (encPi encInShare) :=
    ComputableInPolyTime.pi fun j => ComputableInPolyTime.pi_apply encInShare j.val
  have hHonShare := ComputableInPolyTime.pi_apply encInShare j₀
  have hAggs : ComputableInPolyTime (fun p : In => fun j : Fin 2 => v.aggregate p.1.2 (outsOf p j))
      encIn (encPi encAggShare) :=
    ComputableInPolyTime.pi fun j => by
      have hOutQ : ComputableInPolyTime (fun a : In × RepSh =>
          (v.runPrep a.1.1.1 a.1.1.2 a.2.1.nonce a.2.2.publicShare a.2.2.inputShares).outShares j)
          (encProd encIn encRepSh) (encOption encOutShare) :=
        (ComputableInPolyTime.pi_apply (encOption encOutShare) j).comp (by realize_ppt)
      have hOuts : ComputableInPolyTime (fun a : In => outsOf a j) encIn (encList encOutShare) :=
        ComputableInPolyTime.flatMapWithInput (by realize_ppt)
          (ComputableInPolyTime.optionElimWithInput hOutQ (by realize_ppt) (by realize_ppt))
      realize_ppt
  have hBatchOut : ComputableInPolyTime (fun p : In =>
      let (tr, pays) := dapPrepShardedBatch v I j₀ taskId encodePub encodeShare p.1.1 p.1.2 p.2
      ((⟨p.1.1, tr.reportViews, fun j => v.aggregate p.1.2 (tr.outShares j)⟩ : BV), pays))
      encIn encOut :=
    (by realize_ppt : ComputableInPolyTime (fun p : In =>
      ((⟨p.1.1, p.2.map fun q => ⟨q.2.publicShare, I.restrict q.2.inputShares,
          (v.runPrep p.1.1 p.1.2 q.1.nonce q.2.publicShare q.2.inputShares).rounds⟩,
        fun j => v.aggregate p.1.2 (outsOf p j)⟩ : BV),
        p.2.map fun q => ⟨taskId, q.1.metaBits, encodePub q.2.publicShare,
          encodeShare (q.2.inputShares j₀)⟩)) encIn encOut).of_enc_eq fun p => by
      have h := dapPrepShardedBatch_eq v I j₀ taskId encodePub encodeShare p.1.1 p.1.2 p.2
      simp only [h.1, h.2.1, h.2.2, outsOf]
      rfl
  have hRes : IsPPTOn (encProd encUp encTbl) (encList encOut) (fun p => p.1.2.mapM fun bp => do
      let vk ← v.sampleVerifyKey
      let (tr, pays) := dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk bp.1
        (bp.2.filterMap fun rid => p.2.lookup rid)
      pure (⟨vk, tr.reportViews, fun j => v.aggregate bp.1 (tr.outShares j)⟩, pays)) :=
    IsPPTOn.mapMWith (input := encProd encUp encTbl) (element := encDAPBatchPlanEntry encAggParam)
      (list := fun p => p.1.2) (by realize_ppt) (by realize_ppt)
  have hFlatBytes := ComputableInPolyTime.flatten encByteList
  have hFlatPay := ComputableInPolyTime.flatten encDAPEncryptedPayload
  realize_ppt [dapSingleUploadMultiBatchTranscript, dapUncollectedReports, dapUncollectedOfSharded]

/-- Real fresh-per-batch-`verifyKey` multi-batch 2-aggregator VDAF transcript sampler producing
the encoded per-batch `BatchCoalitionView`s and uncollected `DAPUploadView`s together with the
honest-aggregator `DAPEncryptedPayload`s across all collected batches and uncollected uploads (with
fresh independent sharding per entry and fresh per-batch `vk ← v.sampleVerifyKey`; task-wide
shared-`vk` multi-batch privacy is tracked under `#18410`). -/
@[expose] def dapRealMultiBatchTranscript
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (uncollected : List (DAPBatchReport Measurement Nonce)) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let res ← batchPlan.mapM fun bp => do
    let vk ← v.sampleVerifyKey
    let (trace, payloads) ←
      dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
    let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I :=
      ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
    pure (bv, payloads)
  let (uViews, uPayloads) ←
    dapShardUncollectedWithHonest v I j₀ taskId encodePub encodeShare uncollected
  pure (encodeView (res.map Prod.fst) uViews, (res.map Prod.snd).flatten ++ uPayloads)

/-- Ideal fresh-per-batch-`verifyKey` multi-batch simulator transcript sampler using ONLY per-batch
ideal aggregates `aggFn bp.1 (bp.2.map measurement)`, per-report nonces (via `sim` for collected
batches and `simUpload` for uncollected uploads), and public metadata, never any individual client
measurement. -/
@[expose] def dapIdealMultiBatchTranscript
    (I : Finset (Fin 2))
    (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (simUpload : Nonce → ProbComp (DAPUploadView PublicShare InputShare I))
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (uncollected : List (DAPBatchReport Measurement Nonce)) :
    ProbComp (List Bool × List DAPEncryptedPayload) := do
  let res ← batchPlan.mapM fun bp => do
    let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
      (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
    pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)
  let uViews ← uncollected.mapM fun r => simUpload r.nonce
  let uPayloads := dapDummyPayloadsOfUploadViews taskId encodePub dummyShare uncollected uViews
  pure (encodeView (res.map Prod.fst) uViews, (res.map Prod.snd).flatten ++ uPayloads)

private lemma lookup_append_cons_of_not_mem {κ α : Type} [BEq κ] [LawfulBEq κ] {k : κ} {v : α} :
    ∀ (l₁ l₂ : List (κ × α)), k ∉ l₁.map Prod.fst → (l₁ ++ (k, v) :: l₂).lookup k = some v
  | [], _, _ => by simp
  | (k', v') :: l₁, l₂, h => by
    have hne : (k == k') = false := beq_false_of_ne fun heq => h (heq ▸ List.mem_cons_self)
    simp only [List.cons_append, List.lookup, hne]
    exact lookup_append_cons_of_not_mem l₁ l₂ fun hm => h (List.mem_cons_of_mem _ hm)

private lemma lookup_append_cons_of_ne {κ α : Type} [BEq κ] [LawfulBEq κ] {k k' : κ} {v : α}
    (hne : k' ≠ k) :
    ∀ (l₁ l₂ : List (κ × α)), (l₁ ++ (k, v) :: l₂).lookup k' = (l₁ ++ l₂).lookup k'
  | [], _ => by simp only [List.nil_append, List.lookup, beq_false_of_ne hne]
  | (a, b) :: l₁, l₂ => by
    simp only [List.cons_append, List.lookup]
    cases (k' == a)
    · exact lookup_append_cons_of_ne hne l₁ l₂
    · rfl

private lemma find?_append_cons_of_not_mem {κ α : Type} [BEq κ] [LawfulBEq κ] (key : α → κ)
    {k : κ} {x : α} (hx : key x = k) :
    ∀ (l₁ l₂ : List α), k ∉ l₁.map key → (l₁ ++ x :: l₂).find? (fun z => key z == k) = some x
  | [], _, _ => by simp [hx]
  | a :: l₁, l₂, h => by
    have hne : (key a == k) = false := beq_false_of_ne fun heq => h (heq ▸ List.mem_cons_self)
    simp only [List.cons_append, List.find?, hne]
    exact find?_append_cons_of_not_mem key hx l₁ l₂ fun hm => h (List.mem_cons_of_mem _ hm)

private lemma find?_append_cons_of_ne {κ α : Type} [BEq κ] [LawfulBEq κ] (key : α → κ)
    {k k' : κ} {x : α} (hx : key x = k) (hne : k' ≠ k) :
    ∀ (l₁ l₂ : List α),
      (l₁ ++ x :: l₂).find? (fun z => key z == k') = (l₁ ++ l₂).find? (fun z => key z == k')
  | [], _ => by simp [hx, beq_false_of_ne hne.symm]
  | a :: l₁, l₂ => by
    simp only [List.cons_append, List.find?]
    cases (key a == k')
    · exact find?_append_cons_of_ne key hx hne l₁ l₂
    · rfl

private lemma map_fst_of_mem_support_mapM_key {κ α β : Type} (key : α → κ) (f : α → ProbComp β) :
    ∀ (xs : List α) (tbl : List (κ × (α × β))),
      tbl ∈ (ProbComp.eval (xs.mapM fun x => do let y ← f x; pure (key x, (x, y)))).support →
      tbl.map Prod.fst = xs.map key
  | [], tbl, h => by
    simp only [List.mapM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | x :: xs, tbl, h => by
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨_, ⟨y, _, rfl⟩, tl, htl, rfl⟩
    simp only [List.map_cons, map_fst_of_mem_support_mapM_key key f xs tl htl]

private theorem eval_mapM_lookup_eq_mapM {κ α β : Type} [BEq κ] [LawfulBEq κ]
    (key : α → κ) (f : α → ProbComp β) :
    ∀ (ks : List κ) (xs : List α), (xs.map key).Nodup → ks.Nodup → (∀ k ∈ ks, k ∈ xs.map key) →
      (ProbComp.eval (xs.mapM fun x => do let y ← f x; pure (key x, (x, y)))).map
          (fun tbl => ks.filterMap fun k => tbl.lookup k) =
        ProbComp.eval ((ks.filterMap fun k => xs.find? fun x => key x == k).mapM fun x => do
          let y ← f x; pure (x, y))
  | [], xs, _, _, _ => by
      simp only [List.filterMap_nil, List.mapM_nil, ProbComp.eval_pure]
      exact PMF.map_const _ _
  | k :: ks', xs, hxs, hks, hsub => by
    obtain ⟨hkNot, hks'⟩ := List.nodup_cons.mp hks
    obtain ⟨x, hxMem, hkx⟩ := List.mem_map.mp (hsub k List.mem_cons_self)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hxMem
    have hxs' := hxs
    rw [List.map_append, List.map_cons, List.nodup_append] at hxs'
    have hpreNot : k ∉ pre.map key := fun hm =>
      hxs'.2.2 k hm k (hkx ▸ List.mem_cons_self) rfl
    have hrestNodup : ((pre ++ post).map key).Nodup := by
      rw [List.map_append, List.nodup_append]
      exact ⟨hxs'.1, (List.nodup_cons.mp hxs'.2.1).2, fun a ha b hb =>
        hxs'.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hsub' : ∀ k' ∈ ks', k' ∈ (pre ++ post).map key := fun k' hk' => by
      have hne : k' ≠ k := fun h => hkNot (h ▸ hk')
      have hm := hsub k' (List.mem_cons_of_mem _ hk')
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hkx hne
      · exact Or.inr h2
    have hfindK : (pre ++ x :: post).find? (fun z => key z == k) = some x :=
      find?_append_cons_of_not_mem key hkx pre post hpreNot
    have hfindRest : ks'.filterMap (fun k' => (pre ++ x :: post).find? (fun z => key z == k')) =
        ks'.filterMap (fun k' => (pre ++ post).find? (fun z => key z == k')) :=
      List.filterMap_congr rfl fun k' hk' =>
        find?_append_cons_of_ne key hkx (fun h => hkNot (h ▸ hk')) pre post
    have hcongr :
        (ProbComp.eval (pre.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
            (fun tblPre => (ProbComp.eval (f x)).bind fun y =>
              (ProbComp.eval (post.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
                fun tblPost => PMF.pure ((k :: ks').filterMap fun k' =>
                  (tblPre ++ (key x, (x, y)) :: tblPost).lookup k')) =
          (ProbComp.eval (pre.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
            (fun tblPre => (ProbComp.eval (f x)).bind fun y =>
              (ProbComp.eval (post.mapM fun x => do let y ← f x; pure (key x, (x, y)))).bind
                fun tblPost => PMF.pure ((x, y) :: ks'.filterMap fun k' =>
                  (tblPre ++ tblPost).lookup k')) := by
      refine PMF.bind_congr_on_support _ _ _ fun tblPre hpre => ?_
      have hkPre : k ∉ tblPre.map Prod.fst :=
        (map_fst_of_mem_support_mapM_key key f pre tblPre hpre).symm ▸ hpreNot
      congr 1
      funext y
      congr 1
      funext tblPost
      have hlk : (tblPre ++ (key x, (x, y)) :: tblPost).lookup k = some (x, y) := by
        rw [hkx]
        exact lookup_append_cons_of_not_mem tblPre tblPost hkPre
      have hlrest : ks'.filterMap (fun k' => (tblPre ++ (key x, (x, y)) :: tblPost).lookup k') =
          ks'.filterMap (fun k' => (tblPre ++ tblPost).lookup k') :=
        List.filterMap_congr rfl fun k' hk' => by
          have hne : k' ≠ k := fun h => hkNot (h ▸ hk')
          rw [hkx]
          exact lookup_append_cons_of_ne hne tblPre tblPost
      simp only [List.filterMap_cons, hlk, hlrest]
    rw [PMF.map, eval_mapM_append, List.mapM_cons]
    simp only [pmf_norm, Function.comp_def]
    rw [hcongr]
    simp only [List.filterMap_cons, hfindK, hfindRest, List.mapM_cons, pmf_norm]
    have hih := eval_mapM_lookup_eq_mapM key f ks' (pre ++ post) hrestNodup hks' hsub'
    rw [eval_mapM_append] at hih
    simp only [pmf_norm, PMF.map] at hih
    conv_rhs => rw [← hih]
    pmf_swap

private def splitByLengths {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | n :: ns, xs => xs.take n :: splitByLengths ns (xs.drop n)

private lemma splitByLengths_flatten {α : Type} :
    ∀ (ls : List (List α)), splitByLengths (ls.map List.length) ls.flatten = ls
  | [] => rfl
  | l :: ls => by simp [splitByLengths, splitByLengths_flatten ls]

private lemma length_filterMap_lookup {κ α : Type} [BEq κ] [LawfulBEq κ] (tbl : List (κ × α)) :
    ∀ (ks : List κ), (∀ k ∈ ks, k ∈ tbl.map Prod.fst) →
      (ks.filterMap fun k => tbl.lookup k).length = ks.length
  | [], _ => rfl
  | k :: ks, h => by
    obtain ⟨⟨k', v⟩, hmem, rfl⟩ := List.mem_map.mp (h k List.mem_cons_self)
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.mp
      (List.lookup_isSome_iff.mpr ⟨(k', v), hmem, beq_self_eq_true _⟩)
    simp only [List.filterMap_cons, hv, List.length_cons,
      length_filterMap_lookup tbl ks fun k'' hk'' => h k'' (List.mem_cons_of_mem _ hk'')]

private lemma length_of_mem_support_mapM {α β : Type} (g : α → ProbComp β) :
    ∀ (l : List α) (ys : List β), ys ∈ (ProbComp.eval (l.mapM g)).support → ys.length = l.length
  | [], ys, h => by
    simp only [List.mapM_nil, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | x :: l, ys, h => by
    simp only [List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at h
    rcases h with ⟨_, _, tl, htl, rfl⟩
    simp [length_of_mem_support_mapM g l tl htl]

private lemma eval_mapM_splitByLengths {α β : Type} (g : α → ProbComp β) :
    ∀ (ls : List (List α)),
      (ProbComp.eval (ls.flatten.mapM g)).map (splitByLengths (ls.map List.length)) =
        ProbComp.eval (ls.mapM (List.mapM g))
  | [] => by simp [splitByLengths, pmf_norm]
  | l :: ls => by
    simp only [List.flatten_cons, List.map_cons, List.mapM_cons, eval_mapM_append, pmf_norm,
      PMF.map]
    rw [← eval_mapM_splitByLengths g ls]
    simp only [PMF.map, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ys hys => ?_
    congr 1; funext zs
    have hlen : ys.length = l.length := length_of_mem_support_mapM g l ys hys
    simp [splitByLengths, hlen]

private lemma length_dapResolveBatch (uploads : List (DAPBatchReport Measurement Nonce)) :
    ∀ (ids : List (List Byte)),
      (∀ rid ∈ ids, rid ∈ uploads.map DAPBatchReport.reportId) →
      (dapResolveBatch uploads ids).length = ids.length
  | [], _ => rfl
  | rid :: rids, h => by
    obtain ⟨r, hrMem, hrid⟩ := List.mem_map.mp (h rid List.mem_cons_self)
    have hsome : (uploads.find? fun r => r.reportId == rid).isSome = true :=
      List.find?_isSome.mpr ⟨r, hrMem, beq_iff_eq.mpr hrid⟩
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hsome
    simp only [dapResolveBatch, List.filterMap_cons, hr', List.length_cons]
    exact congrArg Nat.succ (length_dapResolveBatch uploads rids fun x hx =>
      h x (List.mem_cons_of_mem _ hx))

private lemma eval_dapVdafBatchPrepWithHonest_eq_sharded
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce)),
      ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk aggParam
        batch) =
      (ProbComp.eval (batch.mapM fun rep => do
        let sh ← v.shard rep.measurement rep.nonce; pure (rep, sh))).map
          (dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk aggParam)
  | [] => by simp [dapVdafBatchPrepWithHonest, dapPrepShardedBatch, pmf_norm]
  | rep :: rest => by
    simp only [dapVdafBatchPrepWithHonest, List.mapM_cons, pmf_norm, PMF.map_bind, PMF.pure_map]
    congr 1; funext sh
    rw [eval_dapVdafBatchPrepWithHonest_eq_sharded v I j₀ taskId encodePub encodeShare vk aggParam
      rest]
    simp only [PMF.bind_map, Function.comp_def, dapPrepShardedBatch]

private lemma eval_zip_sampleVK_mapM
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) :
    ∀ (plan : List (AggParam × List (DAPBatchReport Measurement Nonce))),
      (ProbComp.eval (plan.mapM fun bp => bp.2.mapM fun rep => do
        let sh ← v.shard rep.measurement rep.nonce; pure (rep, sh))).bind (fun shardedBatches =>
          ProbComp.eval ((plan.zip shardedBatches).mapM fun p => do
            let vk ← v.sampleVerifyKey
            let (trace, payloads) :=
              dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk p.1.1 p.2
            let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
                PrepShare PrepMessage AggShare 2 I :=
              ⟨vk, trace.reportViews, fun j => v.aggregate p.1.1 (trace.outShares j)⟩
            pure (bv, payloads))) =
      ProbComp.eval (plan.mapM fun bp => do
        let vk ← v.sampleVerifyKey
        let (trace, payloads) ←
          dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
        let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
            PrepShare PrepMessage AggShare 2 I :=
          ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
        pure (bv, payloads))
  | [] => by simp [pmf_norm]
  | bp :: rest => by
    simp only [List.mapM_cons, pmf_norm]
    conv_rhs =>
      enter [2, vk]
      rw [eval_dapVdafBatchPrepWithHonest_eq_sharded]
    simp only [pmf_norm, PMF.bind_map, Function.comp_def]
    rw [← eval_zip_sampleVK_mapM v I j₀ taskId encodePub encodeShare rest]
    simp only [List.zip_cons_cons, List.mapM_cons, pmf_norm]
    pmf_swap

private lemma dapUncollectedReports_ids_nodup {Measurement Nonce AggParam : Type}
    (uploads : List (DAPBatchReport Measurement Nonce))
    (batchPlan : List (AggParam × List (List Byte)))
    (hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup) :
    ((dapUncollectedReports uploads batchPlan).map DAPBatchReport.reportId).Nodup :=
  hPoolNodup.sublist (List.Sublist.map _ List.filter_sublist)

private lemma dapUncollectedReports_ids_disjoint {Measurement Nonce AggParam : Type}
    (uploads : List (DAPBatchReport Measurement Nonce))
    (batchPlan : List (AggParam × List (List Byte))) :
    ∀ a ∈ (batchPlan.map Prod.snd).flatten,
      ∀ b ∈ (dapUncollectedReports uploads batchPlan).map DAPBatchReport.reportId, a ≠ b := by
  intro a ha b hb heq
  subst heq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  have hnot := (List.mem_filter.mp hr).2
  have hmem : (batchPlan.map Prod.snd).flatten.contains r.reportId = true :=
    List.contains_iff_mem.mpr ha
  simp only [hmem, Bool.not_true, Bool.false_eq_true] at hnot

private lemma dapResolveBatch_of_sublist {Measurement Nonce : Type}
    (uploads : List (DAPBatchReport Measurement Nonce))
    (hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup) :
    ∀ (sub : List (DAPBatchReport Measurement Nonce)),
      (∀ r ∈ sub, r ∈ uploads) →
      dapResolveBatch uploads (sub.map DAPBatchReport.reportId) = sub
  | [], _ => rfl
  | r :: rs, hsub => by
    have hmem : r ∈ uploads := hsub r List.mem_cons_self
    obtain ⟨pre, post, hEq⟩ := List.append_of_mem hmem
    have hnd := hEq ▸ hPoolNodup
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    have hpreNot : r.reportId ∉ pre.map DAPBatchReport.reportId := fun hm =>
      hnd.2.2 r.reportId hm r.reportId List.mem_cons_self rfl
    have hfind : uploads.find? (fun z => z.reportId == r.reportId) = some r := by
      rw [hEq]
      exact find?_append_cons_of_not_mem DAPBatchReport.reportId rfl pre post hpreNot
    simp only [dapResolveBatch, List.map_cons, List.filterMap_cons, hfind]
    exact congrArg (List.cons r)
      (dapResolveBatch_of_sublist uploads hPoolNodup rs fun x hx =>
        hsub x (List.mem_cons_of_mem r hx))

private lemma collected_append_uncollected_ids_perm {Measurement Nonce AggParam : Type}
    (minBatchSize : ℕ) (uploads : List (DAPBatchReport Measurement Nonce))
    (hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
    (batchPlan : List (AggParam × List (List Byte)))
    (hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
    (hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd)) :
    let ids := (dapUncollectedReports uploads batchPlan).map DAPBatchReport.reportId ++
      (batchPlan.map Prod.snd).flatten
    ids.Nodup ∧ ids.Perm (uploads.map DAPBatchReport.reportId) := by
  intro ids
  have hAllNodup : ids.Nodup := List.nodup_append.mpr
    ⟨dapUncollectedReports_ids_nodup uploads batchPlan hPoolNodup,
      List.nodup_flatten.mpr ⟨fun b hb => (hDisjoint.1 b hb).2, hDisjoint.2⟩,
      fun a ha b hb => (dapUncollectedReports_ids_disjoint uploads batchPlan b hb a ha).symm⟩
  refine ⟨hAllNodup, (List.perm_ext_iff_of_nodup hAllNodup hPoolNodup).mpr fun rid => ?_⟩
  simp only [ids, List.mem_append, dapUncollectedReports, List.mem_map, List.mem_filter,
    Bool.not_eq_true']
  constructor
  · rintro (⟨r, ⟨hr, _⟩, rfl⟩ | hcol)
    · exact ⟨r, hr, rfl⟩
    · obtain ⟨_, hb, hrb⟩ := List.mem_flatten.mp hcol
      obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hb
      exact List.mem_map.mp (hInPool bp hbp rid hrb)
  · rintro ⟨r, hr, rfl⟩
    by_cases hmem : r.reportId ∈ (batchPlan.map Prod.snd).flatten
    · exact Or.inr hmem
    · exact Or.inl ⟨r, ⟨hr, Bool.eq_false_iff.mpr fun hc =>
        hmem (List.contains_iff_mem.mp hc)⟩, rfl⟩

private lemma eval_dapShardUncollectedWithHonest_eq_sharded
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) :
    ∀ (uncollected : List (DAPBatchReport Measurement Nonce)),
      ProbComp.eval (dapShardUncollectedWithHonest v I j₀ taskId encodePub encodeShare
          uncollected) =
        (ProbComp.eval (uncollected.mapM fun rep => do
          let sh ← v.shard rep.measurement rep.nonce; pure (rep, sh))).map
            (dapUncollectedOfSharded I j₀ taskId encodePub encodeShare)
  | [] => by simp [dapShardUncollectedWithHonest, dapUncollectedOfSharded, pmf_norm]
  | rep :: rest => by
    simp only [dapShardUncollectedWithHonest, List.mapM_cons, pmf_norm, PMF.map_bind, PMF.pure_map]
    congr 1; funext sh
    rw [eval_dapShardUncollectedWithHonest_eq_sharded v I j₀ taskId encodePub encodeShare rest]
    simp only [PMF.bind_map, Function.comp_def, dapUncollectedOfSharded, List.map_cons]

private theorem eval_singleUpload_split_batches_uncollected
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (minBatchSize : ℕ) (uploads : List (DAPBatchReport Measurement Nonce))
    (hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
    (batchPlan : List (AggParam × List (List Byte)))
    (hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
    (hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd)) :
    let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
    let uncollected := dapUncollectedReports uploads batchPlan
    let uIds := uncollected.map DAPBatchReport.reportId
    let shardPair (r : DAPBatchReport Measurement Nonce) := do
      let sh ← v.shard r.measurement r.nonce; pure (r, sh)
    (ProbComp.eval (uploads.mapM fun r => do
        let sh ← v.shard r.measurement r.nonce; pure (r.reportId, (r, sh)))).map
      (fun tbl => (uIds :: batchPlan.map Prod.snd).map fun ks =>
        ks.filterMap fun rid => tbl.lookup rid) =
      ProbComp.eval ((uncollected :: resolvedPlan.map Prod.snd).mapM (List.mapM shardPair)) := by
  intro resolvedPlan uncollected uIds shardPair
  let idLists := uIds :: batchPlan.map Prod.snd
  let resLists := uncollected :: resolvedPlan.map Prod.snd
  obtain ⟨hIdsNodup, hIdsPerm⟩ := collected_append_uncollected_ids_perm minBatchSize uploads
    hPoolNodup batchPlan hInPool hDisjoint
  have hMapLen : idLists.map List.length = resLists.map List.length := by
    simp only [idLists, resLists, uIds, resolvedPlan, List.map_cons, List.length_map, List.map_map,
      Function.comp_def]
    exact congrArg (List.cons _) (List.map_congr_left fun bp h =>
      (length_dapResolveBatch uploads bp.2 (hInPool bp h)).symm)
  have hFlat : (idLists.flatten.filterMap fun k => uploads.find? fun x => x.reportId == k) =
      resLists.flatten := by
    rw [show idLists.flatten = uIds ++ (batchPlan.map Prod.snd).flatten from rfl,
      List.filterMap_append,
      show uIds.filterMap (fun k => uploads.find? fun x => x.reportId == k) = uncollected from
        dapResolveBatch_of_sublist uploads hPoolNodup uncollected fun _ h =>
          (List.mem_filter.mp h).1]
    simp [resLists, resolvedPlan, dapResolveBatch, List.filterMap_flatten, List.map_map,
      Function.comp_def]
  trans ((ProbComp.eval (uploads.mapM fun r => do
      let sh ← v.shard r.measurement r.nonce; pure (r.reportId, (r, sh)))).map
      (fun tbl => idLists.flatten.filterMap fun rid => tbl.lookup rid)).map
      (splitByLengths (idLists.map List.length))
  · rw [PMF.map_comp]
    refine PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_
    have hk := map_fst_of_mem_support_mapM_key DAPBatchReport.reportId
      (fun r => v.shard r.measurement r.nonce) uploads tbl htbl
    have hlen : idLists.map List.length =
        (idLists.map fun ks => ks.filterMap fun rid => tbl.lookup rid).map List.length := by
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left fun ks hks => (length_filterMap_lookup tbl ks fun rid hrid =>
        hk.symm ▸ hIdsPerm.subset (List.mem_flatten.mpr ⟨ks, hks, hrid⟩)).symm
    simp only [idLists, Function.comp_def, List.filterMap_flatten, hlen, splitByLengths_flatten]
  · rw [eval_mapM_lookup_eq_mapM DAPBatchReport.reportId (fun r => v.shard r.measurement r.nonce)
      idLists.flatten uploads hPoolNodup hIdsNodup hIdsPerm.subset, hFlat, hMapLen,
      eval_mapM_splitByLengths]

/-- **Single-Upload Disjoint-Batch Reduction:** when every client in `uploads` (distinct
`reportId`s) uploads and shards once, and the collected `batchPlan` satisfies
`BatchCollectionValid minBatchSize` (both within-batch anti-replay `Nodup` and cross-batch
`Pairwise List.Disjoint`), the collected batches and uncollected uploads partition `uploads`
disjointly (`List.nodup_flatten`), so `dapSingleUploadMultiBatchTranscript` has the exact same
distribution as independent sharding (`dapRealMultiBatchTranscript`) over the resolved batches and
`dapUncollectedReports uploads batchPlan` (sampling fresh per-batch `verifyKey` per batch). -/
theorem eval_dapSingleUploadMultiBatchTranscript_eq_real
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    (minBatchSize : ℕ)
    (uploads : List (DAPBatchReport Measurement Nonce))
    (hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
    (batchPlan : List (AggParam × List (List Byte)))
    (hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
    (hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd)) :
    ProbComp.eval (dapSingleUploadMultiBatchTranscript v I j₀ taskId encodePub encodeShare
        encodeView uploads batchPlan) =
      ProbComp.eval (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare encodeView
        (batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2))
        (dapUncollectedReports uploads batchPlan)) := by
  let rp := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
  have hzip : ∀ {α β γ : Type} (l : List α) (f : α → β) (g : α → γ),
      (l.map f).zip (l.map g) = l.map fun x => (f x, g x) :=
    fun _ _ _ => List.ext_getElem (by simp) fun _ _ _ => by simp
  have hSplit := congrArg (·.bind fun
      | us :: bs =>
        (ProbComp.eval ((rp.zip bs).mapM fun q => do
          let vk ← v.sampleVerifyKey
          let (tr, ps) := dapPrepShardedBatch v I j₀ taskId encodePub encodeShare vk q.1.1 q.2
          pure ((⟨vk, tr.reportViews, fun j => v.aggregate q.1.1 (tr.outShares j)⟩ :
            VDAF.BatchCoalitionView _ _ _ _ _ _ _ _), ps))).bind fun rs =>
          let up := dapUncollectedOfSharded I j₀ taskId encodePub encodeShare us
          PMF.pure (encodeView (rs.map Prod.fst) up.1, (rs.map Prod.snd).flatten ++ up.2)
      | [] => PMF.pure ([], []))
    (eval_singleUpload_split_batches_uncollected v minBatchSize uploads hPoolNodup batchPlan
      hInPool hDisjoint)
  simp only [rp, List.map_cons, List.map_map, List.mapM_cons, List.mapM_map, PMF.bind_map,
    Function.comp_def, hzip, pmf_norm] at hSplit
  simp only [dapSingleUploadMultiBatchTranscript, dapRealMultiBatchTranscript, pmf_norm,
    eval_dapShardUncollectedWithHonest_eq_sharded, PMF.bind_map, Function.comp_def]
  rw [← eval_zip_sampleVK_mapM v I j₀ taskId encodePub encodeShare rp]
  simp only [rp, List.mapM_map, Function.comp_def]
  refine hSplit.trans ?_
  pmf_swap

private theorem dapShardUncollectedWithHonest_map_strip
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (validUpload : Measurement → Prop)
    (simUpload : Nonce → ProbComp (DAPUploadView PublicShare InputShare I))
    (hSimUpload : ∀ (m : Measurement) (nonce : Nonce), validUpload m →
      (ProbComp.eval (v.shard m nonce)).map
        (fun sh => (⟨sh.publicShare, I.restrict sh.inputShares⟩ :
          DAPUploadView PublicShare InputShare I)) =
        ProbComp.eval (simUpload nonce))
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (dummyShare : List Bool) :
    ∀ (uncollected : List (DAPBatchReport Measurement Nonce)),
      (∀ r ∈ uncollected, validUpload r.measurement) →
      (ProbComp.eval (dapShardUncollectedWithHonest v I j₀ taskId encodePub encodeShare
          uncollected)).map
        (fun x => (x.1, x.2.map fun p =>
          (⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩ : DAPEncryptedPayload))) =
        (ProbComp.eval (uncollected.mapM fun r => simUpload r.nonce)).map fun uViews =>
          (uViews, dapDummyPayloadsOfUploadViews taskId encodePub dummyShare uncollected uViews)
  | [], _ => by simp [dapShardUncollectedWithHonest, dapDummyPayloadsOfUploadViews, pmf_norm]
  | rep :: rest, hval => by
    simp only [dapShardUncollectedWithHonest, List.mapM_cons, pmf_norm, PMF.map_bind, PMF.pure_map]
    rw [← hSimUpload rep.measurement rep.nonce (hval rep List.mem_cons_self), PMF.bind_map]
    congr 1; funext sh
    have hTail := dapShardUncollectedWithHonest_map_strip v I j₀ validUpload simUpload hSimUpload
      taskId encodePub encodeShare dummyShare rest fun r hr => hval r (List.mem_cons_of_mem rep hr)
    simpa only [PMF.bind_map, Function.comp_def, dapDummyPayloadsOfUploadViews,
      List.zip_cons_cons, List.map_cons] using congrArg (·.bind fun a => PMF.pure
        (⟨sh.publicShare, I.restrict sh.inputShares⟩ :: a.1,
          ⟨taskId, rep.metaBits, encodePub sh.publicShare, dummyShare⟩ :: a.2)) hTail

private theorem dapVdafBatchPrepWithHonest_support
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (dummyShare : List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce))
      (res : VDAF.BatchPrepTrace PublicShare InputShare PrepShare PrepMessage OutShare 2 I ×
        List DAPEncryptedPayload),
      res ∈ (ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare
        vk aggParam batch)).support →
      res.2.length = batch.length ∧
      res.2.map (fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩) =
        dapDummyPayloadsOfBatchView taskId encodePub dummyShare batch res.1.reportViews ∧
      ∀ p ∈ res.2, ∃ sh, p.honestShareBits = encodeShare sh
  | [], res, hmem => by
    simp only [dapVdafBatchPrepWithHonest, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | rep :: rest, res, hmem => by
    simp only [dapVdafBatchPrepWithHonest, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨sh, _, tail, htail, rfl⟩
    obtain ⟨hlen, hmap, hsh⟩ := dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub
      encodeShare dummyShare vk aggParam rest tail htail
    refine ⟨by simp [hlen], by simp [dapDummyPayloadsOfBatchView, hmap], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨sh.inputShares j₀, rfl⟩
    · exact hsh p hp'

private theorem dapVdafBatchPrepWithHonest_map_fst
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (vk : VerifyKey) (aggParam : AggParam) :
    ∀ (batch : List (DAPBatchReport Measurement Nonce)),
      (ProbComp.eval (dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare
        vk aggParam batch)).map Prod.fst =
      ProbComp.eval (v.runBatchPrep I vk aggParam (batch.map toVdafReport))
  | [] => by simp [dapVdafBatchPrepWithHonest, VDAF.runBatchPrep, pmf_norm]
  | rep :: rest => by
    simp only [dapVdafBatchPrepWithHonest, VDAF.runBatchPrep, List.map_cons, toVdafReport,
      pmf_norm, PMF.map_bind]
    congr 1; funext sh
    rw [← dapVdafBatchPrepWithHonest_map_fst v I j₀ taskId encodePub encodeShare vk aggParam rest]
    simp only [PMF.bind_map, Function.comp_def]
    rfl

private theorem dapEncryptPayloadsDummy_map_dummy
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare pkHon : List Bool) :
    ∀ (payloads : List DAPEncryptedPayload),
      dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon payloads =
        dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare pkHon
          (payloads.map fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩)
  | [] => rfl
  | p :: ps => by
    have ih := dapEncryptPayloadsDummy_map_dummy E ks aead labelBits targetRole dummyShare pkHon ps
    simp only [dapEncryptPayloadsDummy, List.map_cons, List.mapM_cons] at ih ⊢
    rw [ih]
    rfl

private lemma eval_mapM_map_eq_mapM {α β γ : Type} (f : α → ProbComp β) (g : β → γ)
    (h : α → ProbComp γ) :
    ∀ (l : List α),
      (∀ x ∈ l, (ProbComp.eval (f x)).map g = ProbComp.eval (h x)) →
      (ProbComp.eval (l.mapM f)).map (List.map g) = ProbComp.eval (l.mapM h)
  | [], _ => by simp [pmf_norm]
  | x :: xs, hx => by
    simp only [List.mapM_cons, pmf_norm, PMF.map_bind, PMF.pure_map, List.map_cons]
    rw [← hx x List.mem_cons_self, ← eval_mapM_map_eq_mapM f g h xs fun y hy =>
      hx y (List.mem_cons_of_mem x hy)]
    simp only [PMF.bind_map, Function.comp_def]

private theorem eval_mapM_realBatch_strip_eq_ideal
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (valid : AggParam → Measurement → Prop) (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (hSim : ∀ (aggParam : AggParam) (reports : List (VDAF.Report Measurement Nonce)),
      (∀ r ∈ reports, valid aggParam r.measurement) →
      ProbComp.eval (v.realBatchView I aggParam reports) =
        ProbComp.eval (sim aggParam (reports.map VDAF.Report.nonce)
          (aggFn aggParam (reports.map VDAF.Report.measurement))))
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool) (dummyShare : List Bool)
    (plan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (hValid : ∀ bp ∈ plan, ∀ r ∈ bp.2, valid bp.1 r.measurement) :
    (ProbComp.eval (plan.mapM fun bp => do
      let vk ← v.sampleVerifyKey
      let (trace, payloads) ←
        dapVdafBatchPrepWithHonest v I j₀ taskId encodePub encodeShare vk bp.1 bp.2
      let bv : VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare 2 I :=
        ⟨vk, trace.reportViews, fun j => v.aggregate bp.1 (trace.outShares j)⟩
      pure (bv, payloads))).map (List.map fun x =>
        (x.1, x.2.map fun p =>
          (⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩ : DAPEncryptedPayload))) =
      ProbComp.eval (plan.mapM fun bp => do
        let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
          (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
        pure (bv,
          dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)) := by
  refine eval_mapM_map_eq_mapM _ _ _ plan fun bp hbp => ?_
  trans ((ProbComp.eval (v.realBatchView I bp.1 (bp.2.map toVdafReport))).map fun bv =>
    (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews))
  · simp only [VDAF.realBatchView, pmf_norm, PMF.map_bind, PMF.pure_map]
    congr 1; funext vk
    rw [← dapVdafBatchPrepWithHonest_map_fst v I j₀ taskId encodePub encodeShare vk bp.1 bp.2]
    simp only [PMF.map, pmf_norm, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun res hres => ?_
    simp only [(dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub encodeShare
      dummyShare vk bp.1 bp.2 res hres).2.1]
  · rw [hSim bp.1 (bp.2.map toVdafReport) fun r hr =>
      let ⟨rep, hrep, heq⟩ := List.mem_map.mp hr
      heq ▸ hValid bp hbp rep hrep]
    simp only [List.map_map, Function.comp_def, toVdafReport, pmf_norm, PMF.map]

/-- **VDAF simulation hop for dummy-encrypted multi-batch DAP transcripts (including uncollected
uploads):** once all honest aggregator shares are replaced by `dummyShare` under HPKE encryption,
a VDAF batch simulator `sim` (for coalition `I`) and upload-shard simulator `simUpload` induce the
exact same `dapMultiReportDummyView` distribution on valid batches and uncollected uploads as the
real multi-batch transcript `dapRealMultiBatchTranscript`. -/
theorem eval_dapMultiReportDummyView_real_eq_ideal
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (labelBits : List Bool) (targetRole : Role) (dummyShare : List Bool)
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (valid : AggParam → Measurement → Prop) (validUpload : Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (hSim : ∀ (aggParam : AggParam) (reports : List (VDAF.Report Measurement Nonce)),
      (∀ r ∈ reports, valid aggParam r.measurement) →
      ProbComp.eval (v.realBatchView I aggParam reports) =
        ProbComp.eval (sim aggParam (reports.map VDAF.Report.nonce)
          (aggFn aggParam (reports.map VDAF.Report.measurement))))
    (simUpload : Nonce → ProbComp (DAPUploadView PublicShare InputShare I))
    (hSimUpload : ∀ (m : Measurement) (nonce : Nonce), validUpload m →
      (ProbComp.eval (v.shard m nonce)).map
        (fun sh => (⟨sh.publicShare, I.restrict sh.inputShares⟩ :
          DAPUploadView PublicShare InputShare I)) =
        ProbComp.eval (simUpload nonce))
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (uncollected : List (DAPBatchReport Measurement Nonce))
    (hValid : ∀ bp ∈ batchPlan, ∀ r ∈ bp.2, valid bp.1 r.measurement)
    (hValidUncollected : ∀ r ∈ uncollected, validUpload r.measurement) :
    ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare encodeView
          batchPlan uncollected)) =
      ProbComp.eval (dapMultiReportDummyView E ks aead labelBits targetRole dummyShare
        (dapIdealMultiBatchTranscript I aggFn sim simUpload taskId encodePub dummyShare encodeView
          batchPlan uncollected)) := by
  simp only [dapMultiReportDummyView, dapRealMultiBatchTranscript, dapIdealMultiBatchTranscript,
    pmf_norm]
  congr 1; funext keys
  rw [← eval_mapM_realBatch_strip_eq_ideal v I j₀ valid aggFn sim hSim taskId encodePub
    encodeShare dummyShare batchPlan hValid, PMF.bind_map]
  congr 1; funext rs
  let strip : DAPEncryptedPayload → DAPEncryptedPayload :=
    fun p => ⟨p.taskId, p.metaBits, p.pubShareBits, dummyShare⟩
  have hUn := congrArg (·.bind fun up =>
      (ProbComp.eval (dapEncryptPayloadsDummy E ks aead labelBits targetRole dummyShare keys.1
        ((rs.map fun x => x.2.map strip).flatten ++ up.2))).bind fun cts =>
        PMF.pure (keys.1, encodeView (rs.map Prod.fst) up.1, cts))
    (dapShardUncollectedWithHonest_map_strip v I j₀ validUpload simUpload hSimUpload taskId
      encodePub encodeShare dummyShare uncollected hValidUncollected)
  simp only [PMF.bind_map, Function.comp_def, List.map_map] at hUn ⊢
  refine (congrArg (PMF.bind _) (funext fun up => ?_)).trans hUn
  rw [dapEncryptPayloadsDummy_map_dummy E ks aead labelBits targetRole dummyShare keys.1
    ((rs.map Prod.snd).flatten ++ up.2), List.map_append, List.map_flatten, List.map_map]
  rfl

private theorem dapRealMultiBatchTranscript_support
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (I : Finset (Fin 2)) (j₀ : Fin 2)
    (taskId : List Bool) (encodePub : PublicShare → List Bool)
    (encodeShare : InputShare → List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    (batchPlan : List (AggParam × List (DAPBatchReport Measurement Nonce)))
    (uncollected : List (DAPBatchReport Measurement Nonce))
    (tr : List Bool × List DAPEncryptedPayload)
    (htr : tr ∈ (ProbComp.eval (dapRealMultiBatchTranscript v I j₀ taskId encodePub encodeShare
      encodeView batchPlan uncollected)).support) :
    tr.2.length = (batchPlan.map fun bp => bp.2.length).sum + uncollected.length ∧
    ∀ p ∈ tr.2, ∃ sh, p.honestShareBits = encodeShare sh := by
  simp only [dapRealMultiBatchTranscript, pmf_norm, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at htr
  rcases htr with ⟨rs, hrs, up, hup, rfl⟩
  replace hrs := (ProbComp.mem_support_mapM_iff _ batchPlan rs).mp hrs
  have hB : (rs.map Prod.snd).flatten.length = (batchPlan.map fun bp => bp.2.length).sum ∧
      ∀ p ∈ (rs.map Prod.snd).flatten, ∃ sh, p.honestShareBits = encodeShare sh := by
    induction hrs with
    | nil => exact ⟨rfl, fun _ h => nomatch h⟩
    | cons hhd _ ih =>
      simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hhd
      rcases hhd with ⟨vk, _, res, hres, rfl⟩
      obtain ⟨hl, _, hs⟩ := dapVdafBatchPrepWithHonest_support v I j₀ taskId encodePub
        encodeShare [] vk _ _ res hres
      exact ⟨by simp [hl, ih.1], fun p hp =>
        (List.mem_append.mp (by simpa using hp)).elim (hs p) (ih.2 p)⟩
  rw [eval_dapShardUncollectedWithHonest_eq_sharded, PMF.mem_support_map_iff] at hup
  rcases hup with ⟨shs, hshs, rfl⟩
  have hlenU := ((ProbComp.mem_support_mapM_iff _ uncollected shs).mp hshs).length_eq
  refine ⟨by simp [hB.1, dapUncollectedOfSharded, hlenU], fun p hp =>
    (List.mem_append.mp hp).elim (hB.2 p) fun hu => ?_⟩
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
  exact ⟨q.2.inputShares j₀, rfl⟩

/-- **Intermediate fixed-instance concrete static semi-honest passive fresh-per-batch-`verifyKey`
single-corrupt-aggregator DAP privacy bound (lemma; falls short of full active/malicious-aggregator
DAP privacy, tracked in `#18410`):**
given any 2-aggregator `1`-private VDAF `v` (`hPriv`, static semi-honest IT privacy) with
single-report upload shard privacy (`hUploadPriv`), and the statically fixed single-corrupt
coalition `I = Finset.univ.erase j₀` (so `I = {1 - j₀}` and `j₀` is the unique honest aggregator
whose shares are HPKE-encrypted), there exist **computationally unbounded** information-theoretic
simulators `(sim, simUpload)` (independent of HPKE primitives, encodings, `uploads`, `batchPlan`,
and `D`) bounding the advantage between the real single-upload transcript (including all uncollected
uploads' `DAPUploadView`s and ciphertexts) and the ideal transcript by the sum over all
`uploads.length` uploaded reports of the single-report DAP confidentiality advantages of the
0-query reduction `dapMultiReportHpkeRed`.

Model restrictions: (1) static single-corrupt-aggregator coalition `I` fixed before `E.keyGen`,
with strictly semi-honest execution of `v.runPrep` and `v.aggregate`; (2) non-adaptive `uploads`
and `batchPlan` with honest-client-only sharding (all collected reports satisfy `valid`, and
uncollected reports are never prepared); (3) passive 0-oracle distinguisher `D` (CPA-level only:
`dapMultiReportHpkeRed` issues `0` decryption queries in both phases); (4) fresh per-batch
`verifyKey` (`query_rand`) matching `VDAF.Basic.IsTPrivate`, not task-wide shared-`verifyKey`
multi-batch privacy (`#18410`); (5) computationally unbounded IT simulators `(sim, simUpload)`;
and (6) a fixed-instance concrete bound lemma (not an asymptotic `Negligible` security theorem). -/
theorem dap_staticSemiHonest_passive_freshVk_privacy_le
    (v : VDAF 2 Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepState PrepShare PrepMessage OutShare AggShare Aggregate)
    (valid : AggParam → Measurement → Prop) (validUpload : Measurement → Prop)
    (aggFn : AggParam → List Measurement → Aggregate)
    (hPriv : v.IsTPrivate 1 valid aggFn)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (hI : I = Finset.univ.erase j₀)
    (hUploadPriv : ∃ simUpload : Nonce → ProbComp (DAPUploadView PublicShare InputShare I),
      ∀ (m : Measurement) (nonce : Nonce), validUpload m →
        (ProbComp.eval (v.shard m nonce)).map
          (fun sh => (⟨sh.publicShare, I.restrict sh.inputShares⟩ :
            DAPUploadView PublicShare InputShare I)) =
          ProbComp.eval (simUpload nonce)) :
    ∃ (sim : AggParam → List Nonce → Aggregate →
        ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
          PrepShare PrepMessage AggShare 2 I))
      (simUpload : Nonce → ProbComp (DAPUploadView PublicShare InputShare I)),
      ∀ (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
        (ks : List Bool → List Bool → List Bool × List Bool)
        (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (labelBits : List Bool) (dummyShare : List Bool)
        (validShare : List Bool → List Bool → Bool)
        (taskId : List Bool) (encodePub : PublicShare → List Bool)
        (encodeShare : InputShare → List Bool)
        (_hValidShare : ∀ sh : InputShare, validShare (encodeShare sh) dummyShare = true)
        (encodeView :
          List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
            PrepShare PrepMessage AggShare 2 I) →
          List (DAPUploadView PublicShare InputShare I) → List Bool)
        (minBatchSize : ℕ)
        (uploads : List (DAPBatchReport Measurement Nonce))
        (_hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
        (batchPlan : List (AggParam × List (List Byte)))
        (_hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
        (_hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd))
        (_hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ uploads, r.reportId ∈ bp.2 →
          valid bp.1 r.measurement)
        (_hValidUpload : ∀ r ∈ uploads, validUpload r.measurement)
        (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool),
      let realTr := dapSingleUploadMultiBatchTranscript v I j₀ taskId encodePub encodeShare
        encodeView uploads batchPlan
      let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
      let uncollected := dapUncollectedReports uploads batchPlan
      let idealTr := dapIdealMultiBatchTranscript I aggFn sim simUpload taskId encodePub dummyShare
        encodeView resolvedPlan uncollected
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex j₀) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin uploads.length,
          Experiment.advantage
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex j₀) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare realTr
                idx.val D) false)
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex j₀) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare realTr
                idx.val D) true) := by
  obtain ⟨sim, hSim⟩ := hPriv I (by rw [hI, Finset.card_erase_of_mem (Finset.mem_univ j₀)]; decide)
  obtain ⟨simUpload, hSimUpload⟩ := hUploadPriv
  refine ⟨sim, simUpload, fun E ks aead labelBits dummyShare validShare taskId encodePub encodeShare
    hValidShare encodeView minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
    hValidMeas hValidUpload D => ?_⟩
  intro realTr resolvedPlan uncollected idealTr
  have hSingleEq := eval_dapSingleUploadMultiBatchTranscript_eq_real v I j₀ taskId encodePub
    encodeShare encodeView minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
  have hSumEq : (resolvedPlan.map fun bp => bp.2.length).sum + uncollected.length =
      uploads.length := by
    have hlen := (collected_append_uncollected_ids_perm minBatchSize uploads hPoolNodup batchPlan
      hInPool hDisjoint).2.length_eq
    have h1 : (resolvedPlan.map fun bp => bp.2.length) = batchPlan.map fun bp => bp.2.length := by
      simpa only [resolvedPlan, List.map_map, Function.comp_def] using
        List.map_congr_left fun bp hbp => length_dapResolveBatch uploads bp.2 (hInPool bp hbp)
    simpa only [h1, List.length_append, List.length_flatten, List.map_map, Function.comp_def,
      List.length_map, Nat.add_comm] using hlen
  have hSupp := fun tr htr => dapRealMultiBatchTranscript_support v I j₀ taskId encodePub
    encodeShare encodeView resolvedPlan uncollected tr (hSingleEq ▸ htr)
  have hValidRes : ∀ bp ∈ resolvedPlan, ∀ r ∈ bp.2, valid bp.1 r.measurement := fun _ hbp r hr =>
    let ⟨bp₀, hbp₀, hEq⟩ := List.mem_map.mp hbp
    let ⟨_, hrid, hfind⟩ := List.mem_filterMap.mp (hEq ▸ hr)
    let hbeq := List.find?_some hfind
    hEq ▸ hValidMeas bp₀ hbp₀ r (List.mem_of_find?_eq_some hfind) (beq_iff_eq.mp hbeq ▸ hrid)
  rw [ProbComp.eval_bind (dapMultiReportDummyView _ _ _ _ _ _ idealTr),
    ← eval_dapMultiReportDummyView_real_eq_ideal E ks aead labelBits (Role.ofAggIndex j₀)
      dummyShare v I j₀ valid validUpload aggFn sim hSim simUpload hSimUpload taskId encodePub
      encodeShare encodeView resolvedPlan uncollected hValidRes fun r hr =>
        hValidUpload r (List.mem_filter.mp hr).1]
  simpa only [dapMultiReportDummyView, ProbComp.eval_bind, realTr, resolvedPlan, uncollected,
    hSingleEq] using dap_multiReport_hpke_hybrid_le E ks aead labelBits (Role.ofAggIndex j₀)
      dummyShare validShare realTr D uploads.length (fun tr htr => (hSupp tr htr).1.trans hSumEq)
      (fun tr htr p hp => let ⟨sh, hsh⟩ := (hSupp tr htr).2 p hp; hsh ▸ hValidShare sh)

private theorem prio3_upload_privacy
    {F Agg : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Agg]
    {inputLen numMul : ℕ} (flp : FLP F inputLen numMul) (truncate : (Fin inputLen → F) →+ Agg)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (hI : I = Finset.univ.erase j₀) :
    ∃ simUpload : Unit → ProbComp (DAPUploadView Unit (Prio3InputShare F inputLen numMul) I),
      ∀ (m : Fin inputLen → F) (nonce : Unit),
        (ProbComp.eval ((prio3SingleChallengeCore flp truncate 2).shard m nonce)).map
            (fun sh => (⟨sh.publicShare, I.restrict sh.inputShares⟩ :
              DAPUploadView Unit (Prio3InputShare F inputLen numMul) I)) =
          ProbComp.eval (simUpload nonce) := by
  refine ⟨fun _ => (fun s => ⟨(), s⟩) <$>
    ProbComp.uniform ((j : I) → Prio3InputShare F inputLen numMul), fun m _ => ?_⟩
  have hne : I ≠ Finset.univ := fun h => by
    have hj : j₀ ∈ I := h ▸ Finset.mem_univ j₀
    rw [hI] at hj
    exact (Finset.mem_erase.mp hj).1 rfl
  simp only [prio3SingleChallengeCore, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, ProbComp.eval_map, ProbComp.eval_uniform]
  have hinner : ∀ π : FLPProof F numMul,
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (⟨m, π⟩ : Prio3InputShare F inputLen numMul))).bind
        (fun shares => PMF.pure (⟨(), I.restrict shares⟩ :
          DAPUploadView Unit (Prio3InputShare F inputLen numMul) I)) =
      (PMF.uniformOfFintype ((j : I) → Prio3InputShare F inputLen numMul)).map
        (fun s => ⟨(), s⟩) := fun π => by
    let mk : ((j : I) → Prio3InputShare F inputLen numMul) →
        DAPUploadView Unit (Prio3InputShare F inputLen numMul) I := fun s => ⟨(), s⟩
    change (ProbComp.eval (ProbComp.sampleAdditiveShares 2
      (⟨m, π⟩ : Prio3InputShare F inputLen numMul))).map (mk ∘ I.restrict) = _
    rw [← PMF.map_comp, ProbComp.eval_restrict_sampleAdditiveShares I hne]
  simp only [hinner, PMF.bind_const]

/-- **Intermediate fixed-instance concrete static semi-honest passive fresh-per-batch-`verifyKey`
single-challenge `Prio3` IT core + `HPKE` DAP privacy bound (lemma; falls short of full
active/malicious-aggregator DAP privacy and full computational CFRG `Prio3`, tracked in `#18410`
and `#18077`):**
composes `VDAF.prio3SingleChallengeCore_semiHonest_privacy` (`VDAF.Prio3`, intermediate
single-challenge IT core under `#18077`), `ProbComp.eval_restrict_sampleAdditiveShares` (for
uncollected uploads), and `dap_reportConf_adv_le` (`HPKE.BaseSecurity`) via
`dap_staticSemiHonest_passive_freshVk_privacy_le` on the single-upload pool model
(`dapSingleUploadMultiBatchTranscript`) with statically fixed single-corrupt-aggregator coalition
`I = Finset.univ.erase j₀`, genuinely consuming
`hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd)`. The computationally
unbounded IT simulators `(sim, simUpload)` are quantified immediately after `(flp, truncate, I, j₀,
hI)` and are independent of the HPKE primitives, encodings, `uploads`, `batchPlan`, and passive
distinguisher `D`. The bound sums over all `uploads.length` uploaded reports (collected and
uncollected), with `q₁ = 0` so `2 * 0 * γ = 0`.

Model restrictions: (1) static semi-honest single-corrupt-aggregator coalition `I`, non-adaptive
`uploads`/`batchPlan`, and honest-client-only sharding (all collected reports valid, no
prepared-then-dropped reports); (2) passive 0-oracle distinguisher `D` (the RHS
`kemIndCcaExperiment` and `aeadIndCcaExperiment` terms are invoked by the 0-query adversary
`dapMultiReportHpkeRed`, so active CCA / AAD integrity is not exercised); (3) fresh per-batch
`verifyKey` (`query_rand`, `#18410`); (4) intermediate `prio3SingleChallengeCore` IT core
(`#18077`); (5) computationally unbounded IT simulators `(sim, simUpload)`; (6) `realTr` is not
fair-coin `IsPPTOn`-certified for odd-prime `F` or non-power-of-two `|flp.Challenge| = |F| -
numMul`; and (7) a fixed-instance concrete bound lemma (not an asymptotic `Negligible` theorem). -/
theorem dap_prio3SingleChallengeCore_staticSemiHonest_passive_freshVk_privacy_le
    {F Agg : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Agg]
    {inputLen numMul : ℕ}
    (flp : FLP F inputLen numMul) (truncate : (Fin inputLen → F) →+ Agg)
    (I : Finset (Fin 2)) (j₀ : Fin 2) (hI : I = Finset.univ.erase j₀) :
    ∃ (sim : Unit → List Unit → Agg →
        ProbComp (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare F inputLen numMul)
          (FLPVerifierMsg F) (FLPVerifierMsg F) Agg 2 I))
      (simUpload : Unit → ProbComp (DAPUploadView Unit (Prio3InputShare F inputLen numMul) I)),
      ∀ (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (_hCorr : E.Correct)
        (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
        (ks : List Bool → List Bool → List Bool × List Bool)
        (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (labelBits : List Bool) (dummyShare : List Bool)
        (validShare : List Bool → List Bool → Bool)
        {ssLen knCap pad : ℕ}
        (_hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
        (_hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
        (_hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
          (encProd encBits encBits kn).length ≤ knCap)
        (_hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
        (taskId : List Bool)
        (encodeShare : Prio3InputShare F inputLen numMul → List Bool)
        (_hValidShare : ∀ sh, validShare (encodeShare sh) dummyShare = true)
        (encodeView :
          List (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare F inputLen numMul)
            (FLPVerifierMsg F) (FLPVerifierMsg F) Agg 2 I) →
          List (DAPUploadView Unit (Prio3InputShare F inputLen numMul) I) → List Bool)
        (minBatchSize : ℕ)
        (uploads : List (DAPBatchReport (Fin inputLen → F) Unit))
        (_hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
        (batchPlan : List (Unit × List (List Byte)))
        (_hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
        (_hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd))
        (_hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ uploads, r.reportId ∈ bp.2 →
          flp.circuit.Valid r.measurement)
        (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool),
      let realTr := dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp truncate 2)
        I j₀ taskId (fun _ => []) encodeShare encodeView uploads batchPlan
      let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
      let uncollected := dapUncollectedReports uploads batchPlan
      let idealTr := dapIdealMultiBatchTranscript I (fun _ ms => (ms.map truncate).sum) sim
        simUpload taskId (fun _ => []) dummyShare encodeView resolvedPlan uncollected
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex j₀) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex j₀)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin uploads.length,
          let A := dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare
            realTr idx.val D
          (2 * Experiment.advantage
              (kemIndCcaExperiment E sampleSS
                (dapKemRed ks aead labelBits (Role.ofAggIndex j₀) validShare ssLen pad A) false)
              (kemIndCcaExperiment E sampleSS
                (dapKemRed ks aead labelBits (Role.ofAggIndex j₀) validShare ssLen pad A) true) +
            2 * Experiment.advantage
              (kdfPrfExperiment ks sampleSS sampleKN
                (dapKdfRed E ks aead labelBits (Role.ofAggIndex j₀) validShare knCap pad A) false)
              (kdfPrfExperiment ks sampleSS sampleKN
                (dapKdfRed E ks aead labelBits (Role.ofAggIndex j₀) validShare knCap pad A) true) +
            Experiment.advantage
              (aeadIndCcaExperiment aead sampleKN validShare
                (dapAeadRed E ks sampleKN aead labelBits (Role.ofAggIndex j₀) pad A) false)
              (aeadIndCcaExperiment aead sampleKN validShare
                (dapAeadRed E ks sampleKN aead labelBits (Role.ofAggIndex j₀) pad A) true)) := by
  obtain ⟨su, hsu⟩ := prio3_upload_privacy flp truncate I j₀ hI
  obtain ⟨sim, simUpload, hE2E⟩ := dap_staticSemiHonest_passive_freshVk_privacy_le
    (prio3SingleChallengeCore flp truncate 2) (fun _ x => flp.circuit.Valid x) (fun _ => True)
    (fun _ ms => (ms.map truncate).sum) (prio3SingleChallengeCore_semiHonest_privacy flp truncate 2)
    I j₀ hI ⟨su, fun m n _ => hsu m n⟩
  refine ⟨sim, simUpload, fun E hCorr sampleSS sampleKN ks aead labelBits dummyShare validShare
    {ssLen knCap pad} hSSLen hKnCap hKnSupp hPtLen taskId encodeShare hValidShare
    encodeView minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
    hValidMeas D => ?_⟩
  refine (hE2E E ks aead labelBits dummyShare validShare taskId (fun _ => []) encodeShare
    hValidShare encodeView minBatchSize uploads hPoolNodup batchPlan hInPool hDisjoint
    hValidMeas (fun _ _ => trivial) D).trans (Finset.sum_le_sum fun idx _ => ?_)
  have hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ ((1 : ℝ≥0) : ℝ) :=
    fun _ _ _ => Game.succProbability_le_one _
  have hRep := dap_reportConf_adv_le E hCorr sampleSS sampleKN ks aead labelBits
    (Role.ofAggIndex j₀) validShare
    (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex j₀) dummyShare
      (dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp truncate 2) I j₀ taskId
        (fun _ => []) encodeShare encodeView uploads batchPlan) idx.val D)
    (isQueryBounded_dapMultiReportHpkeRed_choose E ks aead labelBits (Role.ofAggIndex j₀)
      dummyShare _ idx.val D)
    hEncGuess hSSLen hKnCap hKnSupp hPtLen
  simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using hRep

end EndToEndPrivacy

-- Non-vacuity check 1: 4 uniform PPT/oracle-PPT certificates and 2 `*_fixedInstance`
-- realizability helpers for `dap_reportConf_adv_le` on a concrete bit-level KEM/KDF/AEAD and
-- non-trivial 1-query `DAPReportConfAdv`.
private example :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [true])
        encaps := fun _ => pure ([true], [false, true])
        decaps := fun _ _ => some [false, true] }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss, [false])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let A : DAPReportConfAdv :=
      { choose := fun pk => do
          let r ← List.take 2 <$>
            ProbOracleComp.query ((), encDAPReportQuery ⟨pk, [], [], [], [false, false]⟩)
          pure ⟨[false, false], [true, true], [true], [false], [true], r⟩
        guess := fun _ _ ct => pure (ct.headD false) }
    IsOraclePPTOn encBits encHPKEBaseChoice (dapToHpkeBaseAdv [true] .helper 2 A).choose ∧
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapToHpkeBaseAdv [true] .helper 2 A).guess p.1 p.2.1 p.2.2) ∧
    IsOraclePPTOn encKEMChallengeBits encBool
      (dapKemRed ks aead [true] .helper (fun a b => a.length == b.length) 2 2 A) ∧
    IsOraclePPTOn encUnit encBool
      (fun _ => dapKdfRed E ks aead [true] .helper (fun a b => a.length == b.length) 16 2 A) ∧
    IsPPTOn encUnit encAEADChoice
      (fun _ => (dapAeadRed E ks (pure ([false, true], [false])) aead [true] .helper 2 A).choose) ∧
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (dapAeadRed E ks (pure ([false, true], [false])) aead [true] .helper 2 A).guess
        p.1 p.2) := by
  intro E ks aead A
  have hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits) := by realize_ppt [ks]
  have hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2) encAEADInputBits encBits := by realize_ppt [aead]
  have hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2) encAEADInputBits (encSilentOption encBits) := by
    realize_ppt [aead]
  have hVal : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length == p.2.length)
      (encProd encBits encBits) encBool := by realize_ppt
  have hKG : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen) := by realize_ppt [E]
  have hEn : IsPPTOn encBits (encProd encBits encBits) E.encaps := by realize_ppt [E]
  have hDe : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := by realize_ppt [E]
  have hCh : IsOraclePPTOn encBits encDAPReportChoice A.choose := by realize_ppt [A]
  have hGu : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2) := by
    realize_ppt [A]
  exact ⟨isOraclePPTOn_dapToHpkeBaseAdv_choose [true] .helper 2 A hCh,
    isOraclePPTOn_dapToHpkeBaseAdv_guess [true] .helper 2 A hGu,
    isOraclePPTOn_dapKemRed ks aead [true] .helper _ 2 2 A hKs hEnc hDec hVal hCh hGu,
    isOraclePPTOn_dapKdfRed_fixedInstance E ks aead [true] .helper _ 16 2 A hKG hEn hDe hKs hEnc
      hDec hVal hCh hGu,
    isPPTOn_dapAeadRed_choose_fixedInstance E ks (pure ([false, true], [false])) aead [true]
      .helper 2 A hKG hEn hDe hKs hDec hCh,
    isOraclePPTOn_dapAeadRed_guess E ks (pure ([false, true], [false])) aead [true] .helper
      (knCap := 16) 2 A hDe hKs (by realize_ppt) (by simp) hDec hGu⟩

-- Non-vacuity check 2 (uniform `encUnary` scaling witness + `encUnary` vs pointwise `encUnit`
-- separation): `isOraclePPTOn_dapMultiReportHpkeRed_choose` certifies growing `N = n + 1` report
-- batches and growing unary `idx` uniformly, whereas pointwise `encUnit` collapses and admits
-- exponential `2^n`-bit outputs rejected by uniform `encUnary`.
private example :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [true])
        encaps := fun _ => do let r ← BitString.sampleList 2; pure (r, r)
        decaps := fun _ c => some c }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss, [false])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let sampleTr (n : ℕ) : ProbComp (List Bool × List DAPEncryptedPayload) := do
      let shares ← (List.range (n + 1)).mapM fun _ => BitString.sampleList 2
      pure (shares.flatten, shares.map fun s => ⟨[true], [false], [true], s⟩)
    let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
      fun v => pure (xor (v.2.1.headD false) (((v.2.2.headD ([], [])).2).headD false))
    IsOraclePPTOn (encDAPMultiReportChooseInput encUnary) encDAPReportChoice
      (fun p => (dapMultiReportHpkeRed E ks aead [true] .helper [false, false]
        (sampleTr p.1.1) p.1.2 D).choose p.2) ∧
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapMultiReportHpkeRed E ks aead [true] .helper [false, false]
        (sampleTr 1) 0 D).guess p.1 p.2.1 p.2.2) ∧
    (∀ n : ℕ, IsPPTOn encUnit encBits (fun _ => pure (List.replicate (2 ^ n) false))) ∧
    ¬ IsPPTOn encUnary encBits (fun n : ℕ => pure (List.replicate (2 ^ n) false)) := by
  intro E ks aead sampleTr D
  have hFlat := ComputableInPolyTime.flatten encBits
  have hMapM : IsPPTOn encUnary (encList encBits)
      (fun n : ℕ => (List.range (n + 1)).mapM fun _ => BitString.sampleList 2) :=
    IsPPTOn.mapMWith (input := encUnary) (element := encUnary) (list := fun n => List.range (n + 1))
      (by realize_ppt) (by realize_ppt)
  have hSample : IsPPTOn encUnary encDAPTranscriptOut sampleTr := by
    unfold sampleTr; realize_ppt
  refine ⟨isOraclePPTOn_dapMultiReportHpkeRed_choose encUnary E ks aead [true] .helper
      [false, false] sampleTr D (by realize_ppt [E]) (by realize_ppt [ks]) (by realize_ppt [aead])
      hSample,
    isOraclePPTOn_dapMultiReportHpkeRed_guess E ks aead [true] .helper [false, false]
      (sampleTr 1) 0 D (by realize_ppt [D]),
    fun n => (ComputableInPolyTime.const (encIn := encUnit) (encOut := encBits)
      (List.replicate (2 ^ n) false)).isPPTOn, fun hExp => ?_⟩
  obtain ⟨c, d, hlen⟩ := hExp.length_le
  have hpow : ∀ n : ℕ, 2 ^ n ≤ c * (n + 1) ^ d := fun n => by
    have h := hlen n (List.replicate (2 ^ n) false) (by simp)
    simpa [encBits_apply, encUnary_apply, List.length_replicate] using h
  have hle : ∀ᶠ n : ℕ in Filter.atTop, (c : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d < (2 : ℝ) ^ n := by
    have h2 := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have hlt := h2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 * (c + 1 : ℝ))⁻¹))
    filter_upwards [hlt] with n hn
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hmul := mul_lt_mul_of_pos_right hn hpos
    simp only [Function.comp_apply] at hmul
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < 2 * ((c : ℝ) + 1))
    have hcancel : (2 * ((c : ℝ) + 1)) * ((2 * ((c : ℝ) + 1))⁻¹ * (2 : ℝ) ^ (n + 1)) =
        (2 : ℝ) ^ (n + 1) := by field_simp
    rw [hcancel, pow_succ] at hmul2
    have hpow_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
    nlinarith
  obtain ⟨n, hn⟩ := hle.exists
  have hleN : ((2 ^ n : ℕ) : ℝ) ≤ ((c * (n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hpow n
  push_cast at hleN hn
  linarith

-- Non-vacuity check 3 (uniform `IsPPTOn` witness for `dapSingleUploadMultiBatchTranscript`
-- composed with `isOraclePPTOn_dapMultiReportHpkeRed_choose` on a concrete fair-coin 2-aggregator
-- XOR-sharing VDAF, scaling in `(uploads, batchPlan, idx, pkHon)`):
private example :
    let v : VDAF 2 Bool Unit Unit Unit Unit Bool Bool Bool Bool Bool Bool Bool :=
      { prepRounds := 1, sampleVerifyKey := pure (),
        shard := fun m _ => do
          let r ← BitString.sampleList 1
          let s := r.headD false
          pure ⟨(), Fin.cases s (fun _ => xor m s)⟩,
        prepInit := fun _ _ _ _ _ sh => some ⟨sh, sh⟩,
        prepSharesToPrep := fun _ _ => some false,
        prepNext := fun st _ => .finish st,
        aggregate := fun _ outs => decide (outs.count true % 2 = 1),
        unshard := fun _ aggs _ => some (xor (aggs 0) (aggs 1)) }
    let encView :
        List (VDAF.BatchCoalitionView Unit Unit Bool Bool Bool Bool 2 {0}) →
        List (DAPUploadView Unit Bool {0}) → List Bool :=
      fun bvs uvs =>
        (bvs.map fun bv => bv.aggShares 0) ++
        (uvs.map fun uv => uv.inputShares ⟨0, by simp⟩)
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [true])
        encaps := fun _ => do let r ← BitString.sampleList 1; pure (r, r)
        decaps := fun _ c => some c }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss, [false])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let sampleTr (p : List (DAPBatchReport Bool Unit) × List (Unit × List (List Byte))) :=
      dapSingleUploadMultiBatchTranscript v {0} 1 [true] (fun _ => []) (fun b => [b]) encView
        p.1 p.2
    let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
      fun view => pure (view.2.1.headD false)
    IsPPTOn (encDAPSingleUploadInput encBool encUnit encUnit) encDAPTranscriptOut sampleTr ∧
    IsOraclePPTOn
      (encDAPMultiReportChooseInput (encDAPSingleUploadInput encBool encUnit encUnit))
      encDAPReportChoice
      (fun p => (dapMultiReportHpkeRed E ks aead [true] .helper [false]
        (sampleTr p.1.1) p.1.2 D).choose p.2) := by
  intro v encView E ks aead sampleTr D
  have hShard : IsPPTOn (encProd encBool encUnit) (encVDAFShardOutput encUnit encBool)
      (fun p => v.shard p.1 p.2) := by
    have hPi : ComputableInPolyTime
        (fun p : (Bool × Unit) × List Bool =>
          (Fin.cases (p.2.headD false) (fun _ => xor p.1.1 (p.2.headD false)) : Fin 2 → Bool))
        (encProd (encProd encBool encUnit) encBits) (encPi encBool) :=
      ComputableInPolyTime.pi fun j => by fin_cases j <;> realize_ppt
    exact ((ComputableInPolyTime.const 1).sampleList.map_with
      (f := fun p r => (⟨(), Fin.cases (r.headD false) (fun _ => xor p.1 (r.headD false))⟩ :
        VDAF.ShardOutput Unit Bool 2)) (by realize_ppt)).congr fun _ => by simp [v, pmf_norm]
  have hRunPrep : ComputableInPolyTime
      (fun p => v.runPrep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encVDAFRunPrepInput encUnit encUnit encUnit encUnit encBool)
      (encVDAFPrepTranscript encBool encBool encBool) := by
    let RunIn := ((((Unit × Unit) × Unit) × Unit) × (Fin 2 → Bool))
    have hPiSh : ComputableInPolyTime (fun p : RunIn => fun j : Fin 2 => some (p.2 j))
        (encVDAFRunPrepInput encUnit encUnit encUnit encUnit encBool) (encPi (encOption encBool)) :=
      ComputableInPolyTime.pi fun j => by
        have := ComputableInPolyTime.pi_apply encBool j
        realize_ppt
    refine (by realize_ppt : ComputableInPolyTime
      (fun p : RunIn => (⟨[⟨fun j => some (p.2 j), some false⟩], fun j => some (p.2 j)⟩ :
        VDAF.PrepTranscript Bool Bool Bool 2))
      (encVDAFRunPrepInput encUnit encUnit encUnit encUnit encBool)
      (encVDAFPrepTranscript encBool encBool encBool)).of_enc_eq fun p => by
        congr 1
        simp only [VDAF.runPrep, VDAF.runPrepSteps, VDAF.sequenceFin_some,
          VDAF.trailingContinueRounds, v]
        rfl
  have hAgg : ComputableInPolyTime (fun p : Unit × List Bool => v.aggregate p.1 p.2)
      (encProd encUnit (encList encBool)) encBool := by
    have hCount : ComputableInPolyTime (fun p : Unit × List Bool => p.2.count true)
        (encProd encUnit (encList encBool)) encUnary :=
      ComputableInPolyTime.countWithInput (encIn := encProd encUnit (encList encBool))
        (encA := encBool) (by realize_ppt) (by realize_ppt)
    realize_ppt [v]
  have hView : ComputableInPolyTime (fun p => encView p.1 p.2)
      (encProd
        (encList (encVDAFBatchCoalitionView encUnit encUnit encBool encBool encBool encBool))
        (encList (encDAPUploadView encUnit encBool))) encBits := by
    have hA0 := ComputableInPolyTime.pi_apply encBool (0 : Fin 2)
    have hU0 := ComputableInPolyTime.pi_apply encBool (⟨0, by simp⟩ : ({0} : Finset (Fin 2)))
    unfold encView
    realize_ppt
  have hTr := isPPTOn_dapSingleUploadMultiBatchTranscript encBool encUnit encUnit encUnit encUnit
    encBool encBool encBool encBool encBool v {0} 1 [true] (fun _ => []) (fun b => [b]) encView
    (by realize_ppt [v]) hShard hRunPrep hAgg (by realize_ppt) (by realize_ppt) hView
  exact ⟨hTr, isOraclePPTOn_dapMultiReportHpkeRed_choose
    (encDAPSingleUploadInput encBool encUnit encUnit) E ks aead [true] .helper [false]
    sampleTr D (by realize_ppt [E]) (by realize_ppt [ks]) (by realize_ppt [aead]) hTr⟩

private theorem dapIdealMultiBatchTranscript_eq_of_public_eq
    {Measurement AggParam VerifyKey Nonce PublicShare InputShare
      PrepShare PrepMessage AggShare Aggregate : Type}
    (I : Finset (Fin 2)) (aggFn : AggParam → List Measurement → Aggregate)
    (sim : AggParam → List Nonce → Aggregate →
      ProbComp (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I))
    (simUpload : Nonce → ProbComp (DAPUploadView PublicShare InputShare I))
    (taskId : List Bool) (encodePub : PublicShare → List Bool) (dummyShare : List Bool)
    (encodeView :
      List (VDAF.BatchCoalitionView VerifyKey PublicShare InputShare
        PrepShare PrepMessage AggShare 2 I) →
      List (DAPUploadView PublicShare InputShare I) → List Bool)
    {plan₀ plan₁ : List (AggParam × List (DAPBatchReport Measurement Nonce))}
    {un₀ un₁ : List (DAPBatchReport Measurement Nonce)}
    (h : List.Forall₂ (fun b₀ b₁ =>
      b₀.1 = b₁.1 ∧
      b₀.2.map DAPBatchReport.nonce = b₁.2.map DAPBatchReport.nonce ∧
      b₀.2.map DAPBatchReport.metaBits = b₁.2.map DAPBatchReport.metaBits ∧
      aggFn b₀.1 (b₀.2.map DAPBatchReport.measurement) =
        aggFn b₁.1 (b₁.2.map DAPBatchReport.measurement)) plan₀ plan₁)
    (hunNonce : un₀.map DAPBatchReport.nonce = un₁.map DAPBatchReport.nonce)
    (hunMeta : un₀.map DAPBatchReport.metaBits = un₁.map DAPBatchReport.metaBits) :
    dapIdealMultiBatchTranscript I aggFn sim simUpload taskId encodePub dummyShare encodeView
        plan₀ un₀ =
      dapIdealMultiBatchTranscript I aggFn sim simUpload taskId encodePub dummyShare encodeView
        plan₁ un₁ := by
  have hDummy {α : Type} (getPub : α → PublicShare)
      (l₀ l₁ : List (DAPBatchReport Measurement Nonce)) (vs : List α)
      (hm : l₀.map DAPBatchReport.metaBits = l₁.map DAPBatchReport.metaBits) :
      ((l₀.zip vs).map fun p => (⟨taskId, p.1.metaBits, encodePub (getPub p.2), dummyShare⟩ :
          DAPEncryptedPayload)) =
        ((l₁.zip vs).map fun p => ⟨taskId, p.1.metaBits, encodePub (getPub p.2), dummyShare⟩) := by
    have h (l : List (DAPBatchReport Measurement Nonce)) :
        ((l.zip vs).map fun p => (⟨taskId, p.1.metaBits, encodePub (getPub p.2), dummyShare⟩ :
            DAPEncryptedPayload)) =
          ((l.map DAPBatchReport.metaBits).zip vs).map fun p =>
            ⟨taskId, p.1, encodePub (getPub p.2), dummyShare⟩ := by
      rw [List.zip_map_left, List.map_map]
      rfl
    rw [h l₀, h l₁, hm]
  have hMapM :
      plan₀.mapM (fun bp => do
        let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
          (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
        pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2 bv.reportViews)) =
      plan₁.mapM (fun bp => do
        let bv ← sim bp.1 (bp.2.map DAPBatchReport.nonce)
          (aggFn bp.1 (bp.2.map DAPBatchReport.measurement))
        pure (bv, dapDummyPayloadsOfBatchView taskId encodePub dummyShare bp.2
          bv.reportViews)) := by
    induction h with
    | nil => rfl
    | @cons b₀ b₁ t₀ t₁ hhead _ ih =>
      obtain ⟨hap, hnonce, hmeta, hagg⟩ := hhead
      simp only [List.mapM_cons, ih]
      congr 1
      rw [hagg, hap, hnonce]
      congr 1
      funext bv
      exact congrArg (fun ps => pure (bv, ps))
        (hDummy VDAF.ReportCoalitionView.publicShare b₀.2 b₁.2 bv.reportViews hmeta)
  have hUnMapM : (un₀.mapM fun r => simUpload r.nonce) = (un₁.mapM fun r => simUpload r.nonce) := by
    change un₀.mapM (simUpload ∘ DAPBatchReport.nonce) =
      un₁.mapM (simUpload ∘ DAPBatchReport.nonce)
    rw [← List.mapM_map, ← List.mapM_map, hunNonce]
  simp only [dapIdealMultiBatchTranscript, hMapM, hUnMapM]
  congr 1
  funext res
  congr 1
  funext uViews
  rw [show dapDummyPayloadsOfUploadViews taskId encodePub dummyShare un₀ uViews =
      dapDummyPayloadsOfUploadViews taskId encodePub dummyShare un₁ uViews from
    hDummy DAPUploadView.publicShare un₀ un₁ uViews hunMeta]

-- Positive two-pool witness WITH an uncollected upload for hoisted
-- `dap_prio3SingleChallengeCore_staticSemiHonest_passive_freshVk_privacy_le` over `ZMod 17`
-- (`prio3CountCircuit`): two distinct 5-report pools `uploads₀ ≠ uploads₁` (4 collected reports
-- across 2 batches plus 1 uncollected report `[4]` whose measurement also differs between `0` and
-- `1`) are bounded directly against each other via one shared `(sim, simUpload)` and
-- `Game.advantage_triangle` over all `5` uploaded reports.
private example [Fact (Nat.Prime 17)] (flp : FLP (ZMod 17) 1 1)
    (hcirc : flp.circuit = prio3CountCircuit (ZMod 17)) :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([false], [true])
        encaps := fun _ => pure ([true], [false, true])
        decaps := fun _ _ => some [false, true] }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss.take 2, [false])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let trunc : (Fin 1 → ZMod 17) →+ ZMod 17 :=
      { toFun := fun v => v 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let encSh : Prio3InputShare (ZMod 17) 1 1 → List Bool :=
      fun sh => [decide (sh.measurementShare 0 = 0), decide (sh.measurementShare 0 = 1)]
    let encViews :
        List (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare (ZMod 17) 1 1)
          (FLPVerifierMsg (ZMod 17)) (FLPVerifierMsg (ZMod 17)) (ZMod 17) 2 {0}) →
        List (DAPUploadView Unit (Prio3InputShare (ZMod 17) 1 1) {0}) → List Bool :=
      fun bvs uvs =>
        (bvs.map fun bv => decide (bv.aggShares ⟨0, by simp⟩ = 0)) ++
        (uvs.map fun uv => decide ((uv.inputShares ⟨0, by simp⟩).measurementShare 0 = 0))
    let uploads₀ : List (DAPBatchReport (Fin 1 → ZMod 17) Unit) :=
      [⟨[0], 1, [false], fun _ => 0, ()⟩, ⟨[1], 2, [true], fun _ => 1, ()⟩,
       ⟨[2], 3, [false, true], fun _ => 1, ()⟩, ⟨[3], 4, [true, false], fun _ => 0, ()⟩,
       ⟨[4], 5, [true, true], fun _ => 0, ()⟩]
    let uploads₁ : List (DAPBatchReport (Fin 1 → ZMod 17) Unit) :=
      [⟨[0], 1, [false], fun _ => 1, ()⟩, ⟨[1], 2, [true], fun _ => 0, ()⟩,
       ⟨[2], 3, [false, true], fun _ => 0, ()⟩, ⟨[3], 4, [true, false], fun _ => 1, ()⟩,
       ⟨[4], 5, [true, true], fun _ => 1, ()⟩]
    let plan : List (Unit × List (List Byte)) := [((), [[0], [1]]), ((), [[2], [3]])]
    let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
      fun v => pure (xor (v.2.1.headD false) (((v.2.2.headD ([], [])).2).headD false))
    let realTr (u : List (DAPBatchReport (Fin 1 → ZMod 17) Unit)) :=
      dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp trunc 2) {0} 1 [true]
        (fun _ => []) encSh encViews u plan
    let bound (u : List (DAPBatchReport (Fin 1 → ZMod 17) Unit)) : ℝ≥0 :=
      ∑ idx : Fin u.length,
        let A := dapMultiReportHpkeRed E ks aead [true] (Role.ofAggIndex 1) [false, false]
          (realTr u) idx.val D
        (2 * Experiment.advantage
            (kemIndCcaExperiment E (pure [false, true])
              (dapKemRed ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                2 2 A) false)
            (kemIndCcaExperiment E (pure [false, true])
              (dapKemRed ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                2 2 A) true) +
          2 * Experiment.advantage
            (kdfPrfExperiment ks (pure [false, true]) (pure ([false, true], [false]))
              (dapKdfRed E ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                16 2 A) false)
            (kdfPrfExperiment ks (pure [false, true]) (pure ([false, true], [false]))
              (dapKdfRed E ks aead [true] (Role.ofAggIndex 1) (fun a b => a.length == b.length)
                16 2 A) true) +
          Experiment.advantage
            (aeadIndCcaExperiment aead (pure ([false, true], [false]))
              (fun a b => a.length == b.length)
              (dapAeadRed E ks (pure ([false, true], [false])) aead [true] (Role.ofAggIndex 1)
                2 A) false)
            (aeadIndCcaExperiment aead (pure ([false, true], [false]))
              (fun a b => a.length == b.length)
              (dapAeadRed E ks (pure ([false, true], [false])) aead [true] (Role.ofAggIndex 1)
                2 A) true))
    uploads₀ ≠ uploads₁ ∧
      (dapUncollectedReports uploads₀ plan).length = 1 ∧
      Game.advantage
        (ProbComp.eval (dapMultiReportView E ks aead [true] (Role.ofAggIndex 1)
          (realTr uploads₀) >>= D))
        (ProbComp.eval (dapMultiReportView E ks aead [true] (Role.ofAggIndex 1)
          (realTr uploads₁) >>= D)) ≤
        bound uploads₀ + bound uploads₁ := by
  intro E ks aead trunc encSh encViews uploads₀ uploads₁ plan D realTr bound
  have hval (x : ZMod 17) (hx : x = 0 ∨ x = 1) : flp.circuit.Valid (fun _ : Fin 1 => x) := by
    rw [hcirc]
    rcases hx with rfl | rfl <;>
      simp [prio3CountCircuit, ValidityCircuit.Valid, ValidityCircuit.leftWire,
        ValidityCircuit.rightWire, ValidityCircuit.targetWire, ValidityCircuit.leftLin,
        ValidityCircuit.rightLin, ValidityCircuit.targetLin]
  obtain ⟨sim, simUpload, hSim⟩ :=
    dap_prio3SingleChallengeCore_staticSemiHonest_passive_freshVk_privacy_le flp trunc {0} 1
      (by decide)
  have hInst := fun (u : List (DAPBatchReport (Fin 1 → ZMod 17) Unit)) hnd hin hvm =>
    hSim E (fun _ _ _ he => congrArg some (congrArg Prod.snd (by simpa [E] using he)).symm)
      (pure [false, true]) (pure ([false, true], [false])) ks aead [true] [false, false]
      (fun a b => a.length == b.length) (ssLen := 2) (knCap := 16) (pad := 2)
      (fun _ _ _ h => (Option.some.inj h) ▸ by decide)
      (fun ss _ => by simp [ks, encProd, encBits]; omega)
      (fun _ hkn => (by simpa using hkn : _ = ([false, true], [false])) ▸ by decide)
      (fun _ _ _ _ _ h => (Option.some.inj h) ▸ by simp)
      [true] encSh (fun _ => rfl) encViews 2 u hnd plan hin
      ⟨by simp [plan], by simp [plan, List.Disjoint]⟩ hvm D
  have h0 := hInst uploads₀ (by simp [uploads₀]) (by simp [plan, uploads₀])
    (fun _ _ r hr _ => by
      simp only [uploads₀, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hval 0 (Or.inl rfl) | exact hval 1 (Or.inr rfl))
  have h1 := hInst uploads₁ (by simp [uploads₁]) (by simp [plan, uploads₁])
    (fun _ _ r hr _ => by
      simp only [uploads₁, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        first | exact hval 0 (Or.inl rfl) | exact hval 1 (Or.inr rfl))
  have hIdealEq := dapIdealMultiBatchTranscript_eq_of_public_eq
    {0} (fun _ ms => (ms.map trunc).sum) sim simUpload [true] (fun _ => []) [false, false] encViews
    (plan₀ := plan.map fun bp => (bp.1, dapResolveBatch uploads₀ bp.2))
    (plan₁ := plan.map fun bp => (bp.1, dapResolveBatch uploads₁ bp.2))
    (un₀ := dapUncollectedReports uploads₀ plan)
    (un₁ := dapUncollectedReports uploads₁ plan)
    (by simp [plan, uploads₀, uploads₁, dapResolveBatch, trunc, add_comm])
    (by simp [dapUncollectedReports, plan, uploads₀, uploads₁])
    (by simp [dapUncollectedReports, plan, uploads₀, uploads₁])
  dsimp only at h0 h1
  refine ⟨?_, by simp [dapUncollectedReports, plan, uploads₀], ?_⟩
  · intro heq
    have hhead := congrArg (fun l : List (DAPBatchReport (Fin 1 → ZMod 17) Unit) =>
      (l.headD ⟨[], 0, [], fun _ => 0, ()⟩).measurement 0) heq
    simp [uploads₀, uploads₁] at hhead
  · rw [hIdealEq] at h0
    exact (Game.advantage_triangle _ _ _).trans (add_le_add h0 (Game.advantage_comm _ _ ▸ h1))

-- Negative witness for hoisted `dap_staticSemiHonest_passive_freshVk_privacy_le`: a non-private
-- 2-aggregator VDAF `v_leak` placing the plaintext measurement `m : Bool` in `publicShare` cannot
-- satisfy the hoisted single-batch conclusion for any simulators `(sim, simUpload)`.
private example :
    let v_leak : VDAF 2 Bool Unit Unit Unit Bool Unit Unit Unit Unit Unit Unit Unit :=
      { prepRounds := 0
        sampleVerifyKey := pure ()
        shard := fun m _ => pure ⟨m, fun _ => ()⟩
        prepInit := fun _ _ _ _ _ _ => some ⟨(), ()⟩
        prepSharesToPrep := fun _ _ => some ()
        prepNext := fun _ _ => .finish ()
        aggregate := fun _ _ => ()
        unshard := fun _ _ _ => some () }
    ¬ ∃ (sim : Unit → List Unit → Unit →
          ProbComp (VDAF.BatchCoalitionView Unit Bool Unit Unit Unit Unit 2 {0}))
        (simUpload : Unit → ProbComp (DAPUploadView Bool Unit {0})),
      ∀ (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
        (ks : List Bool → List Bool → List Bool × List Bool)
        (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (labelBits dummyShare : List Bool) (validShare : List Bool → List Bool → Bool)
        (taskId : List Bool) (encodePub : Bool → List Bool) (encodeShare : Unit → List Bool)
        (_hValidShare : ∀ sh : Unit, validShare (encodeShare sh) dummyShare = true)
        (encodeView :
          List (VDAF.BatchCoalitionView Unit Bool Unit Unit Unit Unit 2 {0}) →
          List (DAPUploadView Bool Unit {0}) → List Bool)
        (minBatchSize : ℕ) (uploads : List (DAPBatchReport Bool Unit))
        (_hPoolNodup : (uploads.map DAPBatchReport.reportId).Nodup)
        (batchPlan : List (Unit × List (List Byte)))
        (_hInPool : ∀ bp ∈ batchPlan, ∀ rid ∈ bp.2, rid ∈ uploads.map DAPBatchReport.reportId)
        (_hDisjoint : BatchCollectionValid minBatchSize (batchPlan.map Prod.snd))
        (_hValidMeas : ∀ bp ∈ batchPlan, ∀ r ∈ uploads, r.reportId ∈ bp.2 → True)
        (_hValidUpload : ∀ r ∈ uploads, True)
        (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool),
      let realTr := dapSingleUploadMultiBatchTranscript v_leak {0} 1 taskId encodePub encodeShare
        encodeView uploads batchPlan
      let resolvedPlan := batchPlan.map fun bp => (bp.1, dapResolveBatch uploads bp.2)
      let uncollected := dapUncollectedReports uploads batchPlan
      let idealTr := dapIdealMultiBatchTranscript {0} (fun _ _ => ()) sim simUpload taskId
        encodePub dummyShare encodeView resolvedPlan uncollected
      Game.advantage
          (ProbComp.eval (dapMultiReportView E ks aead labelBits (Role.ofAggIndex 1) realTr >>= D))
          (ProbComp.eval (dapMultiReportDummyView E ks aead labelBits (Role.ofAggIndex 1)
            dummyShare idealTr >>= D)) ≤
        ∑ idx : Fin uploads.length,
          Experiment.advantage
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex 1) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex 1) dummyShare realTr
                idx.val D) false)
            (dapReportConfExperiment E ks aead labelBits (Role.ofAggIndex 1) validShare
              (dapMultiReportHpkeRed E ks aead labelBits (Role.ofAggIndex 1) dummyShare realTr
                idx.val D) true) := by
  intro v_leak ⟨sim, simUpload, hSim⟩
  let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
    { keyGen := pure ([], []), encaps := fun _ => pure ([], []), decaps := fun _ _ => some [] }
  let ks : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([], [])
  let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    { encrypt := fun _ _ _ _ => [], decrypt := fun _ _ _ _ => some [] }
  let encViews :
      List (VDAF.BatchCoalitionView Unit Bool Unit Unit Unit Unit 2 {0}) →
      List (DAPUploadView Bool Unit {0}) → List Bool :=
    fun bvs _ => match bvs with | bv :: _ => (bv.reportViews.map (·.publicShare)) | [] => []
  let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
    fun v => pure (v.2.1.headD false)
  let mkUp (m : Bool) : List (DAPBatchReport Bool Unit) := [⟨[0], 0, [], m, ()⟩]
  have hInst (m : Bool) := hSim E ks aead [] [] (fun _ _ => true) [] (fun b => [b]) (fun _ => [])
    (fun _ => rfl) encViews 1 (mkUp m) (by simp [mkUp]) [((), [[0]])] (by simp [mkUp])
    ⟨by simp, by simp⟩ (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) D
  have hRHS (m : Bool) :
      (∑ idx : Fin (mkUp m).length,
        Experiment.advantage
          (dapReportConfExperiment E ks aead [] (Role.ofAggIndex 1) (fun _ _ => true)
            (dapMultiReportHpkeRed E ks aead [] (Role.ofAggIndex 1) []
              (dapSingleUploadMultiBatchTranscript v_leak {0} 1 [] (fun b => [b]) (fun _ => [])
                encViews (mkUp m) [((), [[0]])]) idx.val D) false)
          (dapReportConfExperiment E ks aead [] (Role.ofAggIndex 1) (fun _ _ => true)
            (dapMultiReportHpkeRed E ks aead [] (Role.ofAggIndex 1) []
              (dapSingleUploadMultiBatchTranscript v_leak {0} 1 [] (fun b => [b]) (fun _ => [])
                encViews (mkUp m) [((), [[0]])]) idx.val D) true)) = 0 :=
    Finset.sum_eq_zero fun _ _ => Game.advantage_self _
  have hReal (m : Bool) :
      ProbComp.eval (dapMultiReportView E ks aead [] (Role.ofAggIndex 1)
        (dapSingleUploadMultiBatchTranscript v_leak {0} 1 [] (fun b => [b]) (fun _ => [])
          encViews (mkUp m) [((), [[0]])]) >>= D) = PMF.pure m := by
    simp [dapMultiReportView, dapSingleUploadMultiBatchTranscript, dapEncryptPayloads,
      dapEncryptOnePayload, dapPrepShardedBatch, dapUncollectedReports, dapUncollectedOfSharded,
      List.mapM_cons, List.mapM_nil, v_leak, E, ks, aead, encViews, D, mkUp, pmf_norm]
  have hIdealEq :
      dapIdealMultiBatchTranscript {0} (fun _ _ => ()) sim simUpload [] (fun b => [b]) [] encViews
        ([((), [[0]])].map fun bp => (bp.1, dapResolveBatch (mkUp false) bp.2))
        (dapUncollectedReports (mkUp false) [((), [[0]])]) =
      dapIdealMultiBatchTranscript {0} (fun _ _ => ()) sim simUpload [] (fun b => [b]) [] encViews
        ([((), [[0]])].map fun bp => (bp.1, dapResolveBatch (mkUp true) bp.2))
        (dapUncollectedReports (mkUp true) [((), [[0]])]) :=
    dapIdealMultiBatchTranscript_eq_of_public_eq {0} (fun _ _ => ()) sim simUpload []
      (fun b => [b]) [] encViews (by simp [dapResolveBatch, mkUp])
      (by simp [dapUncollectedReports, mkUp]) (by simp [dapUncollectedReports, mkUp])
  have h0 := hInst false
  have h1 := hInst true
  dsimp only at h0 h1
  rw [hReal false, hRHS false, hIdealEq] at h0
  rw [hReal true, hRHS true] at h1
  have hle : Game.advantage (PMF.pure false) (PMF.pure true) ≤ 0 + 0 :=
    (Game.advantage_triangle _ _ _).trans (add_le_add h0 (Game.advantage_comm _ _ ▸ h1))
  have hone : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    simp [Game.advantage, Game.succProbability]
  rw [hone] at hle
  norm_num at hle

-- Negative boundary witness 1 (shared-`vk` vs. independent per-batch `vk` marginal): on
-- `flp.Challenge` for `prio3CountCircuit` over `ZMod 17` (`|flp.Challenge| ≥ 2`), no independent
-- per-batch distribution `sim : ProbComp flp.Challenge` can match the diagonal shared-`vk`
-- marginal `(vk, vk)` with advantage `0` across distinguishers inspecting `p.1` and `p.1 == p.2`.
private example [Fact (Nat.Prime 17)] :
    let flp : FLP (ZMod 17) 1 1 :=
      { circuit := prio3CountCircuit (ZMod 17)
        pts := ![0, 1]
        pts_injective := by
          intro i j h
          fin_cases i <;> fin_cases j <;> simp_all }
    let shared2 : ProbComp (flp.Challenge × flp.Challenge) := do
      let vk ← $ᵗ flp.Challenge
      pure (vk, vk)
    ¬ ∃ sim : ProbComp flp.Challenge,
      ∀ D : (flp.Challenge × flp.Challenge) → Bool,
        Game.advantage
          (ProbComp.eval (shared2 >>= fun p => pure (D p)))
          (ProbComp.eval ((do
            let v₁ ← sim
            let v₂ ← sim
            pure (v₁, v₂)) >>= fun p => pure (D p))) = 0 := by
  intro flp shared2 ⟨sim, hZero⟩
  let indep2 : ProbComp (flp.Challenge × flp.Challenge) := do
    let v₁ ← sim
    let v₂ ← sim
    pure (v₁, v₂)
  have hEqProb : ∀ D : (flp.Challenge × flp.Challenge) → Bool,
      ProbComp.eval (shared2 >>= fun p => pure (D p)) true =
        ProbComp.eval (indep2 >>= fun p => pure (D p)) true := fun D => by
    have h1 := congrArg (fun x : ℝ≥0 => (x : ENNReal)) (nnDist_eq_zero.mp (hZero D))
    simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using h1
  have hne {a b : ℕ} (hab : a % 17 ≠ b % 17) : (a : ZMod 17) ≠ (b : ZMod 17) := fun e =>
    hab (by simpa only [ZMod.val_natCast] using congrArg ZMod.val e)
  let c₀ : flp.Challenge := ⟨(2 : ℕ), fun k => by
    fin_cases k
    simpa [flp, FLP.gatePts] using hne (a := 2) (b := 1) (by decide)⟩
  let c₁ : flp.Challenge := ⟨(3 : ℕ), fun k => by
    fin_cases k
    simpa [flp, FLP.gatePts] using hne (a := 3) (b := 1) (by decide)⟩
  have hcNe : c₀ ≠ c₁ := fun h => hne (a := 2) (b := 3) (by decide) (congrArg Subtype.val h)
  have hMem (c : flp.Challenge) : c ∈ (ProbComp.eval sim).support := by
    have hD := hEqProb fun p => decide (p.1 = c)
    have hL : ProbComp.eval (shared2 >>= fun p => pure (decide (p.1 = c))) true =
        (PMF.uniformOfFintype flp.Challenge) c := by
      simp [shared2, pmf_norm]
    have hR : ProbComp.eval (indep2 >>= fun p => pure (decide (p.1 = c))) true =
        ProbComp.eval sim c := by
      simp only [indep2, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      change ((ProbComp.eval sim).bind fun v₁ =>
        (ProbComp.eval sim).bind fun _ => PMF.pure (decide (v₁ = c))) true = _
      simp only [PMF.bind_const]
      simp [pmf_norm]
    rw [hL, hR] at hD
    rw [PMF.mem_support_iff, ← hD]
    simp [PMF.uniformOfFintype_apply]
  have hEq1 : ProbComp.eval (shared2 >>= fun p => pure (decide (p.1 = p.2))) true = 1 := by
    have : Nonempty flp.Challenge := ⟨c₀⟩
    have hne : (Fintype.card flp.Challenge : ENNReal) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [shared2, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _)]
  have hInd1 : ProbComp.eval (indep2 >>= fun p => pure (decide (p.1 = p.2))) true = 1 :=
    (hEqProb fun p => decide (p.1 = p.2)).symm.trans hEq1
  have hFalseZero :
      ProbComp.eval (indep2 >>= fun p => pure (decide (p.1 = p.2))) false = 0 := by
    have hsum := PMF.tsum_coe
      (ProbComp.eval (indep2 >>= fun p => pure (decide (p.1 = p.2))))
    rw [tsum_bool, hInd1] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)
  have hFalseMem :
      false ∈ (ProbComp.eval (indep2 >>= fun p => pure (decide (p.1 = p.2)))).support := by
    simp only [indep2, pmf_norm, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨c₀, hMem c₀, c₁, hMem c₁, by simp [hcNe]⟩
  exact (PMF.mem_support_iff _ _).mp hFalseMem hFalseZero

-- Negative boundary witness 2 (uncollected upload exposed under plaintext AEAD): even when
-- `batchPlan = []` (satisfying `BatchCollectionValid 2 []`), `dapSingleUploadMultiBatchTranscript`
-- includes uncollected uploads' views and ciphertexts, so a plaintext AEAD lets a distinguisher
-- recover the uncollected measurement with exact advantage `1`.
private example [Fact (Nat.Prime 17)] :
    let flp : FLP (ZMod 17) 1 1 :=
      { circuit := prio3CountCircuit (ZMod 17)
        pts := ![0, 1]
        pts_injective := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all }
    let trunc : (Fin 1 → ZMod 17) →+ ZMod 17 :=
      { toFun := fun v => v 0, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([], []), encaps := fun _ => pure ([], []), decaps := fun _ _ => some [] }
    let ks : List Bool → List Bool → List Bool × List Bool := fun _ _ => ([], [])
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun _ pt _ _ => pt, decrypt := fun _ ct _ _ => some ct }
    let encSh : Prio3InputShare (ZMod 17) 1 1 → List Bool :=
      fun sh => List.replicate (sh.measurementShare 0).val true
    let encView :
        List (VDAF.BatchCoalitionView flp.Challenge Unit (Prio3InputShare (ZMod 17) 1 1)
          (FLPVerifierMsg (ZMod 17)) (FLPVerifierMsg (ZMod 17)) (ZMod 17) 2 {0}) →
        List (DAPUploadView Unit (Prio3InputShare (ZMod 17) 1 1) {0}) → List Bool :=
      fun _ uvs => match uvs with
        | uv :: _ => encSh (uv.inputShares ⟨0, by simp⟩)
        | [] => []
    let mkUp (x : ZMod 17) : List (DAPBatchReport (Fin 1 → ZMod 17) Unit) :=
      [⟨[0], 0, [], fun _ => x, ()⟩]
    let D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
      fun v => pure (decide (((v.2.1.length + (v.2.2.headD ([], [])).2.length : ℕ) : ZMod 17) = 1))
    BatchCollectionValid 2 ([] : List (List (List Byte))) ∧
    Game.advantage
      (ProbComp.eval (dapMultiReportView E ks aead [] (Role.ofAggIndex 1)
        (dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp trunc 2) {0} 1 []
          (fun _ => []) encSh encView (mkUp 0) []) >>= D))
      (ProbComp.eval (dapMultiReportView E ks aead [] (Role.ofAggIndex 1)
        (dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp trunc 2) {0} 1 []
          (fun _ => []) encSh encView (mkUp 1) []) >>= D)) = 1 := by
  intro flp trunc E ks aead encSh encView mkUp D
  have hEval (x : ZMod 17) :
      ProbComp.eval (dapMultiReportView E ks aead [] (Role.ofAggIndex 1)
        (dapSingleUploadMultiBatchTranscript (prio3SingleChallengeCore flp trunc 2) {0} 1 []
          (fun _ => []) encSh encView (mkUp x) []) >>= D) = PMF.pure (decide (x = 1)) := by
    simp only [dapMultiReportView, dapSingleUploadMultiBatchTranscript, dapUncollectedReports,
      dapUncollectedOfSharded, dapEncryptPayloads, dapEncryptOnePayload, prio3SingleChallengeCore,
      mkUp, E, ks,
      aead, encView, D, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil,
      List.flatten_nil, List.filter_cons, List.filter_nil, List.contains_nil, Bool.not_false,
      ↓reduceIte, List.filterMap_cons, List.filterMap_nil, List.lookup, beq_self_eq_true,
      List.nil_append, List.headD_cons, encSh, List.length_replicate, pmf_norm]
    trans ((ProbComp.eval (flp.prove (fun _ => x))).bind fun _ => PMF.pure (decide (x = 1)))
    · refine PMF.bind_congr_on_support _ _ _ fun π _ => ?_
      trans ((ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (⟨fun _ => x, π⟩ : Prio3InputShare (ZMod 17) 1 1))).bind fun _ =>
            PMF.pure (decide (x = 1)))
      · refine PMF.bind_congr_on_support _ _ _ fun shares hsh => ?_
        have hsum := congrFun (congrArg Prio3InputShare.measurementShare
          (ProbComp.sum_sampleAdditiveShares (⟨fun _ => x, π⟩ : Prio3InputShare (ZMod 17) 1 1)
            hsh)) 0
        simp only [Fin.sum_univ_two, Prio3InputShare.add_measurementShare, Pi.add_apply] at hsum
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_replicate, Nat.cast_add,
          ZMod.natCast_zmod_val]
        change PMF.pure (decide ((shares 0).measurementShare 0 +
          (shares 1).measurementShare 0 = 1)) = PMF.pure (decide (x = 1))
        rw [hsum]
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _
  refine ⟨⟨(fun _ h => nomatch h), List.Pairwise.nil⟩, ?_⟩
  rw [hEval 0, hEval 1]
  simp [Game.advantage, Game.succProbability]

-- Negative boundary witness 3 (active 1-query CCA vs. universal passive 0-query
-- `dapMultiReportHpkeRed`): on an AAD-ignoring 1-bit OTP AEAD with uniform key sampler
-- `sampleKN`, the active 1-query splicing adversary `A_act` achieves exact advantage `1` in both
-- `dapReportConfExperiment` and `aeadIndCcaExperiment` (via `dapAeadRed`), whereas for every
-- passive distinguisher `D`, `dapMultiReportHpkeRed` issues `0` queries in both phases and
-- `dapAeadRed ... (dapMultiReportHpkeRed ... D)` has exact `aeadIndCcaExperiment` advantage `0`.
private example :
    let E : KEM (List Bool) (List Bool) (List Bool) (List Bool) :=
      { keyGen := pure ([], []),
        encaps := fun _ => pure ([], [false]),
        decaps := fun _ _ => some [false] }
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss _ => (ss, [])
    let sampleKN : ProbComp (List Bool × List Bool) :=
      (fun k => ([k], [])) <$> ProbComp.uniform Bool
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun k pt _ _ => List.zipWith xor pt k
        decrypt := fun k ct _ _ => some (List.zipWith xor ct k) }
    let valid : List Bool → List Bool → Bool := fun a b => a.length == b.length
    let A_act : DAPReportConfAdv :=
      { choose := fun _ => pure ⟨[false], [true], [], [false], [], []⟩
        guess := fun _ encStar ctStar => do
          let r ← ProbOracleComp.query ((), encDAPReportQuery ⟨encStar, [], [true], [], ctStar⟩)
          pure (r == encSilentOption encBits (some [true])) }
    let sampleTr : ProbComp (List Bool × List DAPEncryptedPayload) :=
      pure ([], [⟨[], [false], [], [true]⟩])
    let A_pas (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :=
      dapMultiReportHpkeRed E ks aead [] .helper [false] sampleTr 0 D
    (∀ pk, (A_act.choose pk).IsQueryBounded 0) ∧
    (∀ st enc ct, (A_act.guess st enc ct).IsQueryBounded 1) ∧
    Experiment.advantage
      (dapReportConfExperiment E ks aead [] .helper valid A_act false)
      (dapReportConfExperiment E ks aead [] .helper valid A_act true) = 1 ∧
    Experiment.advantage
      (aeadIndCcaExperiment aead sampleKN valid
        (dapAeadRed E ks sampleKN aead [] .helper 0 A_act) false)
      (aeadIndCcaExperiment aead sampleKN valid
        (dapAeadRed E ks sampleKN aead [] .helper 0 A_act) true) = 1 ∧
    (∀ D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool,
      (∀ pk, ((A_pas D).choose pk).IsQueryBounded 0) ∧
      (∀ st enc ct, ((A_pas D).guess st enc ct).IsQueryBounded 0) ∧
      Experiment.advantage
        (aeadIndCcaExperiment aead sampleKN valid
          (dapAeadRed E ks sampleKN aead [] .helper 0 (A_pas D)) false)
        (aeadIndCcaExperiment aead sampleKN valid
          (dapAeadRed E ks sampleKN aead [] .helper 0 (A_pas D)) true) = 0) := by
  intro E ks sampleKN aead valid A_act sampleTr A_pas
  have hActRep (b : Bool) :
      ProbComp.eval (dapReportConfExperiment E ks aead [] .helper valid A_act b) = PMF.pure b := by
    simp only [dapReportConfExperiment, A_act, dapReportOpenFn, E, ks, aead, valid, runWith_norm,
      pmf_norm, List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte,
      decDAPReportQuery.decode_enc]
    cases b <;> simp [pmf_norm]
  have hActAead (b : Bool) :
      ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
        (dapAeadRed E ks sampleKN aead [] .helper 0 A_act) b) = PMF.pure b := by
    rw [dapAeadRed, eval_aeadIndCcaExperiment_hpkeBaseAeadRed]
    simp only [dapToHpkeBaseAdv, dapQueryToHpkeHandler, sampleKN, E, ks, aead, valid, A_act,
      ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map, runWith_norm, pmf_norm,
      Decoder.decode_enc, List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte]
    refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
    cases b <;> cases k <;>
      simp [runWith_norm, pmf_norm, dapWordAAD, encTripleBits, encProd, encBits, encSilentOption]
  have hPas (D : (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool) :
      ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
        (dapAeadRed E ks sampleKN aead [] .helper 0 (A_pas D)) false) =
      ProbComp.eval (aeadIndCcaExperiment aead sampleKN valid
        (dapAeadRed E ks sampleKN aead [] .helper 0 (A_pas D)) true) := by
    rw [dapAeadRed, eval_aeadIndCcaExperiment_hpkeBaseAeadRed,
      eval_aeadIndCcaExperiment_hpkeBaseAeadRed]
    simp only [dapToHpkeBaseAdv, A_pas, dapMultiReportHpkeRed, dapEncryptPayloads,
      dapEncryptPayloadsDummy, sampleKN, sampleTr, E, ks, aead, valid,
      defaultDAPEncryptedPayload, List.take_zero, List.drop_succ_cons, List.drop_nil,
      List.mapM_nil, List.getD_cons_zero, List.length_cons, List.length_nil, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map,
      runWith_norm, pmf_norm]
    ext r
    simp only [PMF.bind_apply, tsum_bool, PMF.uniformOfFintype_apply,
      List.zipWith_cons_cons, List.zipWith_nil_left, Bool.true_xor, Bool.false_xor, Bool.not_false,
      Bool.not_true]
    rw [add_comm]
  refine ⟨fun _ => .pure _ 0,
    fun _ _ _ => by simpa only [A_act, Nat.add_zero] using
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0,
    ?_, ?_, fun D => ⟨fun _ => .sample _, fun _ _ _ => .sample _, ?_⟩⟩
  · rw [Experiment.advantage, hActRep false, hActRep true]
    simp [Game.advantage, Game.succProbability]
  · rw [Experiment.advantage, hActAead false, hActAead true]
    simp [Game.advantage, Game.succProbability]
  · rw [Experiment.advantage, hPas D, Game.advantage_self]

end Cslib.Crypto.Protocols.DAP
