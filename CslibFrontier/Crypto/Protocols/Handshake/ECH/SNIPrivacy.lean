/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HPKE.Security
public import CslibFrontier.Crypto.Protocols.Handshake.ECH.Games
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# TLS Encrypted Client Hello (ECH, RFC 9849): SNI Privacy and GREASE Reductions

This module proves fixed-instance concrete game-hop reduction lemmas, query bounds, and
fixed-instance efficiency/realizability helpers for the two confidentiality properties of TLS
Encrypted Client Hello (RFC 9849, March 2026), stacking directly onto
`CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity` and
`CslibFrontier.Crypto.Protocols.HPKE.Security`:

1. **Active SNI privacy / backend indistinguishability (`ech_sniPrivacy_adv_le_hpkeBase`,
   `ech_sniPrivacy_adv_le`):** translates any active two-stage ECH SNI adversary `A : ECHSniAdv`
   (querying the client-facing server's ECH trial-decryption oracle bound to
   `echInfo = echInfoOf pk`, modeling `"tls ech\0" || ECHConfig(pk)`) via `echSniToHpkeAdv` into an
   `HPKEBaseCCAAdv`, establishing exact distribution equivalence with
   `HPKE.hpkeBaseIndCca2Experiment`, preserving the Phase-1 query bound
   (`isQueryBounded_echSniToHpkeAdv_choose`), stacking directly onto
   `HPKE.hpkeBase_indCca2_adv_le` (KEM-CCA + `2 * q₁ * γ` + KDF-PRF + AEAD-CCA), and proving
   dynamic-input oracle-PPT certificates (`isOraclePPTOn_echSniToHpkeAdv_choose`,
   `isOraclePPTOn_echSniToHpkeAdv_guess`).
2. **GREASE ECH indistinguishability (`ech_grease_adv_le`, `ech_grease_dhkem_adv_le`):**
   bounds any passive distinguisher between real ECH (RFC 9849 §6.1) and GREASE ECH
   (RFC 9849 §6.2.1) under an explicit `(inner, outerAAD)` admissibility predicate `valid` by four
   explicit reductions (KEM-CCA `echGreaseKemRed`, KDF-PRF `echGreaseKdfRed`, one-time AEAD
   `IND$-CPA` `echGreaseAeadRed`, and KEM encapsulation pseudorandomness `echGreaseEncRed`) with
   explicit query bounds (`isQueryBounded_echGreaseKemRed`, `isQueryBounded_echGreaseKdfRed`),
   `CloseTo` approximate-sampler transfer for the KDF and AEAD reductions, and
   efficiency/realizability helpers for all four. For RFC 9180 `DHKEMParams.toWordKEM`,
   `dhkemToWordKEM_enc_eq_keyGen_pk` proves that a real encapsulation is identically distributed to
   a fresh KEM public key, eliminating the fourth term (`ech_grease_dhkem_adv_le`) while
   parameterizing `echGreaseKdfRed` and `echGreaseAeadRed` by an arbitrary scalar sampler
   `sampleSk : ProbComp (ZMod q)ˣ` (such as `Cslib.Crypto.sampleUnitZMod q w`) via
   `dhkemApproxKEM` with `4 * δ` statistical-distance transfer.

## Scope

The theorems in this module are fixed-instance concrete reduction lemmas (`Adv(A) ≤ ...`), not
asymptotic security theorems. Dynamic-input certificates (`echSniToHpkeAdv`, `echGreaseKemRed`,
`echGreaseAeadRed.guess`, `echGreaseEncRed`) bound runtime polynomially in bit-string input length
while holding scheme parameters fixed; the `encUnit`-domain helpers
(`isOraclePPTOn_echGreaseKdfRed_fixedInstance`, `isPPTOn_echGreaseAeadRed_choose_fixedInstance`)
certify only fixed-instance finite-time fair-coin realizability (not uniform polynomial runtime in
a growing security parameter; uniform lifting is tracked in `#18408` / `#5293`). Because exact
`DHKEMParams.toWordKEM` draws exact `ProbComp.uniform (ZMod q)ˣ` (whose atom probability
`1 / (q - 1)` is non-dyadic unless `q - 1` is a power of `2`), `ech_grease_adv_le` and
`ech_grease_dhkem_adv_le` parameterize `echGreaseKdfRed` and `echGreaseAeadRed` by an approximate
KEM / scalar sampler (`dhkemApproxKEM`, e.g., with `Cslib.Crypto.sampleUnitZMod`) with `CloseTo`
transfer, enabling fair-coin realization on arbitrary prime-order groups (mirroring `TLS13Core`).
All bounds inherit the model boundaries documented in
`CslibFrontier.Crypto.Protocols.Handshake.ECH.Games`: `outerAAD` is chosen prior to `E.encaps`;
`echSniPrivacyExperiment` omits `ServerHello` and `accept_confirmation`; `echGreaseExperiment`
omits `config_id`, cipher suite, and `ServerHello`; and instantiating `ks` with
`HPKESuiteParams.toWordKeySchedule` appends a `0x80` sentinel byte via `bitsToBytesISO`
(`#18314`).

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.ECH.echSniToHpkeAdv`: explicit reduction from active ECH SNI
  privacy to Base-mode HPKE `IND-CCA2`.
* `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseKemRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseKdfRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseAeadRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseEncRed`: explicit GREASE ECH reductions to
  KEM-CCA, KDF-PRF, one-time AEAD `IND$-CPA`, and KEM encapsulation uniformity.
* `Cslib.Crypto.Protocols.Handshake.ECH.dhkemApproxKEM`: approximate-sampler `DHKEM` wrapper
  drawing scalars from an arbitrary `sampleSk : ProbComp (ZMod q)ˣ`.

## Main results

* `Cslib.Crypto.Protocols.Handshake.ECH.eval_echSniPrivacy_eq_hpkeBase`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ech_sniPrivacy_adv_le_hpkeBase`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ech_sniPrivacy_adv_le`: fixed-instance intermediate active
  ECH SNI payload-confidentiality reduction lemmas stacked on `HPKE.hpkeBase_indCca2_adv_le`.
* `Cslib.Crypto.Protocols.Handshake.ECH.isQueryBounded_echSniToHpkeAdv_choose`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echSniToHpkeAdv_choose`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echSniToHpkeAdv_guess`: query-count
  preservation and fixed-parameter dynamic-input oracle-PPT helpers for `echSniToHpkeAdv`.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_grease_adv_le`,
  `Cslib.Crypto.Protocols.Handshake.ECH.dhkemToWordKEM_enc_eq_keyGen_pk`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ech_grease_dhkem_adv_le`: fixed-instance intermediate
  GREASE outer-payload indistinguishability reduction lemmas with `CloseTo` approximate-sampler
  transfer for arbitrary KEMs and 3-term specialization to RFC 9180 `DHKEM`.
* `Cslib.Crypto.Protocols.Handshake.ECH.isQueryBounded_echGreaseKemRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isQueryBounded_echGreaseKdfRed`: explicit query bounds
  (`0` and `1`) for the oracle-access GREASE reductions.
* `Cslib.Crypto.Protocols.Handshake.ECH.computableInPolyTime_echByteAlignedValid`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echGreaseKemRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echGreaseKdfRed_fixedInstance`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isPPTOn_echGreaseAeadRed_choose_fixedInstance`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isPPTOn_echGreaseAeadRed_guess`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isPPTOn_echGreaseEncRed`: dynamic-input and fixed-instance
  finite-time fair-coin realizability helpers for the four GREASE reductions.

## References

* E. Rescorla, K. Oku, N. Sullivan, and C. A. Wood, *TLS Encrypted Client Hello*, IETF RFC 9849,
  March 2026, Sections 6.1, 6.1.3, 6.2.1, 7.1, 10.1, 10.10.4, and 10.11.
* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Sections 4.1 and 6.1 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.ECH

open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.HPKE
open scoped ENNReal NNReal

/-! ### 1. Active SNI Privacy / Backend Indistinguishability Reduction to Base-Mode HPKE -/

/-- Stateless forwarding handler lifting each ECH trial-decryption query `(enc, outerAAD, ct)` into
a Base-mode HPKE decryption query `(enc, echInfo, outerAAD, ct)` capped at `q.ct.length + pad + 1`
bits. -/
private def echSniForwardHandler (echInfo : List Bool) (pad : ℕ) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let q := decECHSniQuery.decode req.2
  List.take (q.ct.length + pad + 1) <$>
    ProbOracleComp.query ((), encHPKEBaseQuery ⟨q.enc, echInfo, q.outerAAD, q.ct⟩)

/-- **Explicit active ECH SNI-privacy reduction to Base-mode HPKE `IND-CCA2`:** computes
`info := echInfoOf pk` (modeling `"tls ech\0" || ECHConfig(pk)`), forwards every Phase-1 and
Phase-2 ECH trial-decryption query `(enc, outerAAD, ct)` to the HPKE `OpenBase` oracle with
`info`, and carries `(info, c.state)` from Phase 1 to Phase 2 inside `HPKEBaseChoice.state`. -/
noncomputable def echSniToHpkeAdv (echInfoOf : List Bool → List Bool) (pad : ℕ) (A : ECHSniAdv) :
    HPKEBaseCCAAdv where
  choose pk := do
    let info := echInfoOf pk
    let c ← OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (echSniForwardHandler info pad))
      (A.choose pk)
    return ⟨c.inner₀, c.inner₁, info, c.outerAAD, encProd encBits encBits (info, c.state)⟩
  guess state encStar ctStar :=
    let p := (Decoder.pair Decoder.bits Decoder.bits).decode state
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (echSniForwardHandler p.1 pad))
      (A.guess p.2 encStar ctStar)

private theorem length_encSilentOption_openFn_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (sk : List Bool) (q : HPKEBaseQuery) :
    (encSilentOption encBits (hpkeBaseOpenFn E ks aead sk q)).length ≤ q.ct.length + pad + 1 := by
  cases hm : hpkeBaseOpenFn E ks aead sk q with
  | none => enc_len
  | some m =>
    simp only [hpkeBaseOpenFn, Option.bind_eq_some_iff] at hm
    obtain ⟨_, _, hdec⟩ := hm
    have := hPtLen _ _ _ _ _ hdec
    enc_len

/-- **Exact distribution equivalence:** `echSniPrivacyExperiment` has the identical output
distribution as `HPKE.hpkeBaseIndCca2Experiment` against `echSniToHpkeAdv`. -/
theorem eval_echSniPrivacy_eq_hpkeBase
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (validInner : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : ECHSniAdv) (bit : Bool) :
    ProbComp.eval (echSniPrivacyExperiment E ks aead echInfoOf validInner A bit) =
      ProbComp.eval (hpkeBaseIndCca2Experiment E ks aead validInner
        (echSniToHpkeAdv echInfoOf pad A) bit) := by
  simp only [echSniPrivacyExperiment, hpkeBaseIndCca2Experiment, echSniToHpkeAdv,
    runWith_norm, pmf_norm]
  peel_binds keys
  congr 1
  · congr 2
    funext req
    simp only [echSniForwardHandler, hpkeBasePhase1Oracle, echPhase1Oracle, echOpenFn,
      runWith_norm, pmf_norm, decHPKEBaseQuery.decode_enc]
    exact (congrArg PMF.pure (List.take_of_length_le
      (length_encSilentOption_openFn_le E ks aead hPtLen keys.2 _))).symm
  · funext choice
    cases validInner choice.inner₀ choice.inner₁
    · rfl
    · simp only [↓reduceIte, ProbComp.eval_bind, runWith_norm, pmf_norm,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      generalize (if bit then choice.inner₁ else choice.inner₀) = target
      peel_binds encOut
      congr 2
      funext req
      simp only [echSniForwardHandler, hpkeBasePhase2Oracle, echPhase2Oracle, echOpenFn,
        runWith_norm, pmf_norm, decHPKEBaseQuery.decode_enc]
      rcases decECHSniQuery.decode req.2 with ⟨enc, aad, ct⟩
      simp only [beq_iff_eq, HPKEBaseQuery.mk.injEq, ECHSniQuery.mk.injEq, true_and]
      split_ifs
      · simp
      · exact (congrArg PMF.pure (List.take_of_length_le
          (length_encSilentOption_openFn_le E ks aead hPtLen keys.2 _))).symm

/-- **Phase-1 query-count preservation:** `echSniToHpkeAdv.choose` issues the exact same number
of decryption queries as `A.choose`. -/
theorem isQueryBounded_echSniToHpkeAdv_choose (echInfoOf : List Bool → List Bool) (pad : ℕ)
    (A : ECHSniAdv) {pk : List Bool} {q₁ : ℕ} (hQ₁ : (A.choose pk).IsQueryBounded q₁) :
    ((echSniToHpkeAdv echInfoOf pad A).choose pk).IsQueryBounded q₁ := by
  dsimp only [echSniToHpkeAdv]
  refine (hQ₁.interpret fun
    | .inl m => ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)
    | .inr req => by
      simp only [OracleComp.sumHandler, echSniForwardHandler, Sum.elim_inr,
        OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- **Fixed-instance intermediate active ECH SNI reduction to Base-mode HPKE `IND-CCA2`**
(same fixed-instance scope and model boundaries as `ech_sniPrivacy_adv_le`): the SNI distinguishing
advantage of any active adversary `A` is bounded by the Base-mode HPKE `IND-CCA2` advantage of
`echSniToHpkeAdv echInfoOf pad A`. -/
theorem ech_sniPrivacy_adv_le_hpkeBase
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (validInner : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : ECHSniAdv) :
    Experiment.advantage
        (echSniPrivacyExperiment E ks aead echInfoOf validInner A false)
        (echSniPrivacyExperiment E ks aead echInfoOf validInner A true) ≤
      Experiment.advantage
        (hpkeBaseIndCca2Experiment E ks aead validInner (echSniToHpkeAdv echInfoOf pad A) false)
        (hpkeBaseIndCca2Experiment E ks aead validInner
          (echSniToHpkeAdv echInfoOf pad A) true) := by
  simp only [Experiment.advantage,
    eval_echSniPrivacy_eq_hpkeBase E ks aead echInfoOf validInner hPtLen A]
  exact le_rfl

/-- **Fixed-instance intermediate single-shot payload-confidentiality reduction lemma** (a step of
RFC 9849 §§6.1, 7.1, 10.1 SNI privacy; falls short of an asymptotic security theorem and omits
`ServerHello`, `accept_confirmation`, and `enc`-dependent `ClientHelloOuterAAD`, with
`toWordKeySchedule`'s `0x80` sentinel tracked in `#18314`): stacks `ech_sniPrivacy_adv_le_hpkeBase`
directly onto `HPKE.hpkeBase_indCca2_adv_le`, decomposing active single-shot payload
indistinguishability into KEM-CCA, Phase-1 encapsulation guessing (`2 * q₁ * γ`), KDF-PRF, and
one-time AEAD-CCA advantages. -/
theorem ech_sniPrivacy_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (validInner : List Bool → List Bool → Bool)
    {ssLen knCap pad q₁ : ℕ} {γ : ℝ≥0}
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (A : ECHSniAdv) (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁) :
    let B := echSniToHpkeAdv echInfoOf pad A
    Experiment.advantage
        (echSniPrivacyExperiment E ks aead echInfoOf validInner A false)
        (echSniPrivacyExperiment E ks aead echInfoOf validInner A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment E sampleSS (hpkeBaseKemRed ks aead validInner ssLen B) false)
          (kemIndCcaExperiment E sampleSS (hpkeBaseKemRed ks aead validInner ssLen B) true) +
      2 * (q₁ : ℝ≥0) * γ +
      2 * Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed E ks aead validInner knCap B) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (hpkeBaseKdfRed E ks aead validInner knCap B) true) +
      Experiment.advantage
          (aeadIndCcaExperiment aead sampleKN validInner
            (hpkeBaseAeadRed E ks sampleKN aead pad B) false)
          (aeadIndCcaExperiment aead sampleKN validInner
            (hpkeBaseAeadRed E ks sampleKN aead pad B) true) := by
  intro B
  exact (ech_sniPrivacy_adv_le_hpkeBase E ks aead echInfoOf validInner hPtLen A).trans
    (hpkeBase_indCca2_adv_le E hCorr sampleSS sampleKN ks aead validInner B
      (fun pk => isQueryBounded_echSniToHpkeAdv_choose echInfoOf pad A (hQ₁ pk))
      hEncGuess hSSLen hKnCap hKnSupp hPtLen)

/-! #### Fixed-parameter dynamic-input oracle-PPT helpers for `echSniToHpkeAdv` -/

/-- Dynamic-input oracle-PPT helper for `(echSniToHpkeAdv echInfoOf pad A).choose` (bounds runtime
polynomially in the bit-string public key `pk` while holding fixed `echInfoOf` and `pad` constant).
-/
theorem isOraclePPTOn_echSniToHpkeAdv_choose (echInfoOf : List Bool → List Bool) (pad : ℕ)
    (A : ECHSniAdv)
    (hEchInfo : ComputableInPolyTime echInfoOf encBits encBits)
    (hChoose : IsOraclePPTOn encBits encECHSniChoice A.choose) :
    IsOraclePPTOn encBits encHPKEBaseChoice (echSniToHpkeAdv echInfoOf pad A).choose := by
  unfold echSniToHpkeAdv echSniForwardHandler
  realize_oracle_ppt

/-- Dynamic-input oracle-PPT helper for `(echSniToHpkeAdv echInfoOf pad A).guess` (bounds runtime
polynomially in `(state, encStar, ctStar)` while holding fixed `pad` constant). -/
theorem isOraclePPTOn_echSniToHpkeAdv_guess (echInfoOf : List Bool → List Bool) (pad : ℕ)
    (A : ECHSniAdv)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (echSniToHpkeAdv echInfoOf pad A).guess p.1 p.2.1 p.2.2) := by
  unfold echSniToHpkeAdv echSniForwardHandler
  realize_oracle_ppt

/-! ### 2. GREASE ECH Indistinguishability Reductions (RFC 9849 §§6.2.1, 10.10.4) -/

/-- **Explicit GREASE-to-KEM reduction (0 decryption queries):** given KEM challenge
`ch = (pk, enc*, ss_chal)`, runs `A.choose pk`, checks `valid choice.inner choice.outerAAD`,
derives `(k, n) := ks ch.key (echInfoOf ch.pk)`, seals `choice.inner`, and returns
`A.guess choice.state ch.ct ct`. -/
noncomputable def echGreaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (valid : List Bool → List Bool → Bool) (A : ECHGreaseAdv)
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) : FunctionOracleComp Unit Bool := do
  let choice ← ProbOracleComp.sample (A.choose ch.pk)
  if valid choice.inner choice.outerAAD then
    let kn := ks ch.key (echInfoOf ch.pk)
    let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
    ProbOracleComp.sample (A.guess choice.state ch.ct ct)
  else
    return false

/-- **Explicit GREASE-to-KDF-PRF reduction (at most 1 query at `echInfoOf keys.1`):** generates
`(pk, sk)` via `E.keyGen`, runs `A.choose pk`, checks `valid choice.inner choice.outerAAD`, runs
`E.encaps pk`, queries the KDF-PRF oracle at `echInfoOf pk` (capped at `knCap` bits), seals
`choice.inner`, and returns `A.guess choice.state encOut.1 ct`. -/
noncomputable def echGreaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (valid : List Bool → List Bool → Bool) (knCap : ℕ)
    (A : ECHGreaseAdv) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample (A.choose keys.1)
  if valid choice.inner choice.outerAAD then
    let encOut ← ProbOracleComp.sample (E.encaps keys.1)
    let raw ← List.take knCap <$> ProbOracleComp.query ((), echInfoOf keys.1)
    let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
    ProbOracleComp.sample (A.guess choice.state encOut.1 ct)
  else
    return false

/-- **Explicit GREASE-to-AEAD-`IND$-CPA` reduction:** samples `(pk, sk)`, runs `A.choose pk` and
`E.encaps pk`, forwards `(inner, outerAAD)` to the one-time AEAD `IND$-CPA` challenger while
stashing `(choice.state, encOut.1)`, and passes `(encOut.1, ct)` to `A.guess`. -/
noncomputable def echGreaseAeadRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (A : ECHGreaseAdv) : AEADIndDollarAdv where
  choose := do
    let keys ← E.keyGen
    let choice ← A.choose keys.1
    let encOut ← E.encaps keys.1
    return ⟨choice.inner, choice.outerAAD, encProd encBits encBits (choice.state, encOut.1)⟩
  guess state ct :=
    let p := (Decoder.pair Decoder.bits Decoder.bits).decode state
    A.guess p.1 p.2 ct

/-- **Explicit GREASE-to-KEM-encapsulation-distribution reduction:** given `(pk, enc)`, runs
`A.choose pk`, checks `valid choice.inner choice.outerAAD`, samples a uniform GREASE payload of
length `ctLen choice.inner.length`, and runs `A.guess choice.state enc payG`. -/
noncomputable def echGreaseEncRed (ctLen : ℕ → ℕ) (valid : List Bool → List Bool → Bool)
    (A : ECHGreaseAdv) (pk enc : List Bool) : ProbComp Bool := do
  let choice ← A.choose pk
  if valid choice.inner choice.outerAAD then
    let payG ← BitString.sampleList (ctLen choice.inner.length)
    A.guess choice.state enc payG
  else
    return false

/-- `echGreaseKemRed` issues **zero** external KEM-decapsulation queries. -/
theorem isQueryBounded_echGreaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (valid : List Bool → List Bool → Bool) (A : ECHGreaseAdv)
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) :
    (echGreaseKemRed ks aead echInfoOf valid A ch).IsQueryBounded 0 := by
  dsimp only [echGreaseKemRed]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind (m := 0) fun choice => ?_
  split_ifs
  · exact ProbOracleComp.IsQueryBounded.sample _
  · exact .pure _ 0

/-- `echGreaseKdfRed` issues at most **one** external KDF-PRF oracle query. -/
theorem isQueryBounded_echGreaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (valid : List Bool → List Bool → Bool) (knCap : ℕ)
    (A : ECHGreaseAdv) :
    (echGreaseKdfRed E aead echInfoOf valid knCap A).IsQueryBounded 1 := by
  dsimp only [echGreaseKdfRed]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun _ =>
    (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun choice => ?_
  split_ifs
  · exact (ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun _ =>
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).bind (m := 0) fun _ =>
          ProbOracleComp.IsQueryBounded.sample _
  · exact .pure _ 1

/-- Hybrid 1 for GREASE indistinguishability: real `enc`, independent `ss ← sampleSS`. -/
private noncomputable def greaseHybrid1
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (valid : List Bool → List Bool → Bool)
    (A : ECHGreaseAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← A.choose keys.1
  if valid choice.inner choice.outerAAD then
    let encOut ← E.encaps keys.1
    let ss ← sampleSS
    let kn := ks ss (echInfoOf keys.1)
    let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
    A.guess choice.state encOut.1 ct
  else
    return false

/-- Hybrid 2 for GREASE indistinguishability: real `enc`, independent `(k, n) ← sampleKN`. -/
private noncomputable def greaseHybrid2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : ECHGreaseAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← A.choose keys.1
  if valid choice.inner choice.outerAAD then
    let encOut ← E.encaps keys.1
    let kn ← sampleKN
    let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
    A.guess choice.state encOut.1 ct
  else
    return false

/-- Hybrid 3 for GREASE indistinguishability: real `enc`, uniform GREASE `payG`. -/
private noncomputable def greaseHybrid3
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ctLen : ℕ → ℕ) (valid : List Bool → List Bool → Bool) (A : ECHGreaseAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← A.choose keys.1
  if valid choice.inner choice.outerAAD then
    let encOut ← E.encaps keys.1
    let payG ← BitString.sampleList (ctLen choice.inner.length)
    A.guess choice.state encOut.1 payG
  else
    return false

/-- Statistical-distance transfer for swapping `E` to `EApprox` across a single GREASE hybrid
drawing `(keys ← keyGen, choice ← A.choose keys.1, encOut ← encaps keys.1)`. -/
private theorem advantage_grease_swap_kem
    (E EApprox : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    {δKG δEnc : ℝ≥0}
    (hKG : CloseTo (ProbComp.eval E.keyGen) (ProbComp.eval EApprox.keyGen) δKG)
    (hEnc : ∀ keys ∈ (ProbComp.eval EApprox.keyGen).support,
      CloseTo (ProbComp.eval (E.encaps keys.1)) (ProbComp.eval (EApprox.encaps keys.1)) δEnc)
    (valid : List Bool → List Bool → Bool) (A : ECHGreaseAdv)
    (cont : List Bool → ECHGreaseChoice → List Bool × List Bool → Experiment) :
    Game.advantage
      (ProbComp.eval (do
        let keys ← E.keyGen
        let choice ← A.choose keys.1
        if valid choice.inner choice.outerAAD then
          let encOut ← E.encaps keys.1
          cont keys.1 choice encOut
        else return false))
      (ProbComp.eval (do
        let keys ← EApprox.keyGen
        let choice ← A.choose keys.1
        if valid choice.inner choice.outerAAD then
          let encOut ← EApprox.encaps keys.1
          cont keys.1 choice encOut
        else return false)) ≤ δKG + δEnc := by
  rw [← Game.closeTo_iff_advantage_le, ENNReal.coe_add]
  simp only [ProbComp.eval_bind]
  refine hKG.bind fun keys hkeys => CloseTo.bind_right _ fun choice _ => ?_
  cases valid choice.inner choice.outerAAD
  · exact (CloseTo.refl _).mono zero_le
  · simp only [↓reduceIte, ProbComp.eval_bind]
    exact (hEnc keys hkeys).bind_left _

/-- **Fixed-instance intermediate GREASE outer-payload indistinguishability reduction lemma**
(a step of RFC 9849 §§6.2.1, 10.10.4; falls short of an asymptotic security theorem, chooses
`outerAAD` before `E.encaps`, omits `config_id`, cipher suite, and `ServerHello`, and inherits
`#18314` when `ks = HPKESuiteParams.toWordKeySchedule`): bounds distinguishing advantage under
admissibility guard `valid` by KEM-CCA, KDF-PRF, one-time AEAD `IND$-CPA`, and KEM
encapsulation-distribution advantages across `echGreaseKemRed`, `echGreaseKdfRed EApprox`,
`echGreaseAeadRed EApprox`, and `echGreaseEncRed`, plus `2 * (δKG + δEnc)` statistical-distance
transfer for an approximate KEM `EApprox` (setting `EApprox = E`, `δKG = δEnc = 0` recovers the
exact-sampler bound). -/
theorem ech_grease_adv_le
    (E EApprox : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    {δKG δEnc : ℝ≥0}
    (hKG : CloseTo (ProbComp.eval E.keyGen) (ProbComp.eval EApprox.keyGen) δKG)
    (hEnc : ∀ keys ∈ (ProbComp.eval EApprox.keyGen).support,
      CloseTo (ProbComp.eval (E.encaps keys.1)) (ProbComp.eval (EApprox.encaps keys.1)) δEnc)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (sampleGreaseEnc : ProbComp (List Bool)) (ctLen : ℕ → ℕ)
    (valid : List Bool → List Bool → Bool)
    {knCap : ℕ}
    (hKnCap : ∀ ss pk, (encProd encBits encBits (ks ss (echInfoOf pk))).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (A : ECHGreaseAdv) :
    Experiment.advantage
        (echGreaseExperiment E ks aead echInfoOf sampleGreaseEnc ctLen valid A false)
        (echGreaseExperiment E ks aead echInfoOf sampleGreaseEnc ctLen valid A true) ≤
      Experiment.advantage
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfoOf valid A) false)
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfoOf valid A) true) +
      Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (echGreaseKdfRed EApprox aead echInfoOf valid knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (echGreaseKdfRed EApprox aead echInfoOf valid knCap A) true) +
      Experiment.advantage
          (aeadIndDollarExperiment aead sampleKN ctLen valid (echGreaseAeadRed EApprox A) false)
          (aeadIndDollarExperiment aead sampleKN ctLen valid (echGreaseAeadRed EApprox A) true) +
      Experiment.advantage
          (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen valid A) false)
          (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen valid A) true) +
      2 * (δKG + δEnc) := by
  have hring (a b c d e : ℝ≥0) : a + e + b + c + e + d = a + b + c + d + 2 * e := by ring
  rw [← hring]
  game_trans [ProbComp.eval (greaseHybrid1 E sampleSS ks aead echInfoOf valid A),
    ProbComp.eval (greaseHybrid1 EApprox sampleSS ks aead echInfoOf valid A),
    ProbComp.eval (greaseHybrid2 EApprox sampleKN aead valid A),
    ProbComp.eval (greaseHybrid3 EApprox ctLen valid A),
    ProbComp.eval (greaseHybrid3 E ctLen valid A)]
  on_goal 7 => exact le_rfl
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
    all_goals
      simp only [echGreaseExperiment, greaseHybrid1, kemIndCcaExperiment, echGreaseKemRed,
        Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
      peel_binds keys
      rw [PMF.bind_comm (ProbComp.eval (E.encaps keys.1))]
      peel_binds choice
      cases valid choice.inner choice.outerAAD <;>
        simp only [Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm, PMF.bind_const]
    pmf_swap
  · exact advantage_grease_swap_kem E EApprox hKG hEnc valid A fun pk c out =>
      sampleSS >>= fun ss =>
        let kn := ks ss (echInfoOf pk)
        A.guess c.state out.1 (aead.encrypt kn.1 c.inner c.outerAAD kn.2)
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
    · simp only [greaseHybrid1, kdfPrfExperiment, echGreaseKdfRed, Bool.false_eq_true,
        ↓reduceIte, runWith_norm, pmf_norm]
      rw [PMF.bind_comm (ProbComp.eval sampleSS)]
      peel_binds keys
      rw [PMF.bind_comm (ProbComp.eval sampleSS)]
      peel_binds choice
      cases valid choice.inner choice.outerAAD
      · simp [runWith_norm, PMF.bind_const]
      · simp only [↓reduceIte, runWith_norm, pmf_norm, List.take_of_length_le (hKnCap _ _),
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        pmf_swap
    · simp only [greaseHybrid2, kdfPrfExperiment, echGreaseKdfRed, ↓reduceIte,
        ProbOracleComp.eval_runState, eval_cachedSamplerOracle, runWith_norm, cachedDistOracle,
        Cslib.memoize, pmf_norm]
      peel_binds keys choice
      cases valid choice.inner choice.outerAAD
      · simp [runWith_norm]
      · simp only [↓reduceIte, List.lookup_nil, runWith_norm, pmf_norm]
        peel_binds encOut kn
        rw [List.take_of_length_le (hKnSupp kn kn_mem),
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_) <;>
    · simp only [greaseHybrid2, greaseHybrid3, aeadIndDollarExperiment, echGreaseAeadRed,
        Bool.false_eq_true, ↓reduceIte, pmf_norm,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      peel_binds keys choice
      cases valid choice.inner choice.outerAAD <;> simp [PMF.bind_const]
  · rw [Game.advantage_comm]
    exact advantage_grease_swap_kem E EApprox hKG hEnc valid A fun _ c out =>
      BitString.sampleList (ctLen c.inner.length) >>= A.guess c.state out.1
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_) <;>
    · simp only [greaseHybrid3, echGreaseExperiment, kemEncDistExperiment, echGreaseEncRed,
        Bool.false_eq_true, ↓reduceIte, pmf_norm]
      peel_binds keys
      rw [PMF.bind_comm]
      peel_binds choice
      cases valid choice.inner choice.outerAAD <;> simp [PMF.bind_const]

/-- **Exact RFC 9180 `DHKEM` encapsulation uniformity (RFC 9849 §6.2.1):** for any prime-order
`DHKEMParams` with nonzero generator `p.g ≠ 0` and any generated recipient public key `keys.1`,
the encapsulated ciphertext `Prod.fst <$> p.toWordKEM.encaps keys.1` has the exact same
distribution as a freshly generated KEM public key `Prod.fst <$> p.toWordKEM.keyGen`. -/
theorem dhkemToWordKEM_enc_eq_keyGen_pk {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) :
    ∀ keys ∈ (ProbComp.eval p.toWordKEM.keyGen).support,
      ProbComp.eval (Prod.fst <$> p.toWordKEM.encaps keys.1) =
        ProbComp.eval (Prod.fst <$> p.toWordKEM.keyGen) := by
  intro keys hkeys
  dsimp only [DHKEMParams.toWordKEM] at hkeys ⊢
  supp_cases hkeys with ⟨skR, rfl⟩
  simp only [bitsToBytesBE?_bytesToBitsBE, pmf_norm]
  peel_binds skE
  obtain ⟨out, henc, _⟩ := dhkem_decap_encap p hg skR skE
  obtain ⟨_, _, hmk⟩ := Option.map_eq_some_iff.mp henc
  subst hmk
  simp only [henc, pmf_norm]

/-- Approximate-sampler variant of `DHKEMParams.toWordKEM` drawing recipient and ephemeral scalars
from `sampleSk : ProbComp (ZMod q)ˣ` (e.g. `Cslib.Crypto.sampleUnitZMod q w`) instead of exact
`ProbComp.uniform (ZMod q)ˣ`, enabling fair-coin realizability on arbitrary prime-order groups
with `CloseTo` statistical-distance transfer. -/
@[expose] noncomputable def dhkemApproxKEM {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (sampleSk : ProbComp (ZMod q)ˣ) :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := do
    let sk ← sampleSk
    return (bytesToBitsBE (p.pkOfSk sk), encScalarZMod q sk)
  encaps pkBits := do
    let skE ← sampleSk
    match bitsToBytesBE? pkBits with
    | none => return ([], [])
    | some pkBytes =>
      match p.encap pkBytes skE with
      | some out => return (bytesToBitsBE out.enc, bytesToBitsBE out.sharedSecret)
      | none => return ([], [])
  decaps := p.toWordKEM.decaps

/-- **Fixed-instance 3-term GREASE ECH outer-payload reduction lemma for RFC 9180 `DHKEM`**
(inherits the fixed-instance scope and model boundaries of `ech_grease_adv_le`): when GREASE
samples a fresh valid `DHKEM` public key (`Prod.fst <$> p.toWordKEM.keyGen`, RFC 9849 §6.2.1),
the encapsulation-distribution gap vanishes identically, leaving KEM-CCA + KDF-PRF + AEAD
`IND$-CPA` + `4 * δ` statistical-distance transfer for an arbitrary scalar sampler
`sampleSk : ProbComp (ZMod q)ˣ` (setting `sampleSk = ProbComp.uniform (ZMod q)ˣ` and `δ = 0`
recovers the exact-sampler bound; setting `sampleSk = Cslib.Crypto.sampleUnitZMod q w` yields
fair-coin realizable KDF and AEAD reductions on any prime-order group). -/
theorem ech_grease_dhkem_adv_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0)
    (sampleSk : ProbComp (ZMod q)ˣ) {δ : ℝ≥0}
    (hSk : CloseTo (PMF.uniformOfFintype (ZMod q)ˣ) (ProbComp.eval sampleSk) δ)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (ctLen : ℕ → ℕ) (valid : List Bool → List Bool → Bool)
    {knCap : ℕ}
    (hKnCap : ∀ ss pk, (encProd encBits encBits (ks ss (echInfoOf pk))).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (A : ECHGreaseAdv) :
    let E := p.toWordKEM
    let EApprox := dhkemApproxKEM p sampleSk
    let sampleGreaseEnc := Prod.fst <$> E.keyGen
    Experiment.advantage
        (echGreaseExperiment E ks aead echInfoOf sampleGreaseEnc ctLen valid A false)
        (echGreaseExperiment E ks aead echInfoOf sampleGreaseEnc ctLen valid A true) ≤
      Experiment.advantage
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfoOf valid A) false)
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfoOf valid A) true) +
      Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN
            (echGreaseKdfRed EApprox aead echInfoOf valid knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN
            (echGreaseKdfRed EApprox aead echInfoOf valid knCap A) true) +
      Experiment.advantage
          (aeadIndDollarExperiment aead sampleKN ctLen valid (echGreaseAeadRed EApprox A) false)
          (aeadIndDollarExperiment aead sampleKN ctLen valid (echGreaseAeadRed EApprox A) true) +
      4 * δ := by
  intro E EApprox sampleGreaseEnc
  have hKG : CloseTo (ProbComp.eval E.keyGen) (ProbComp.eval EApprox.keyGen) δ := by
    simp only [E, EApprox, DHKEMParams.toWordKEM, dhkemApproxKEM, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    exact hSk.bind_left _
  have hEnc : ∀ keys ∈ (ProbComp.eval EApprox.keyGen).support,
      CloseTo (ProbComp.eval (E.encaps keys.1)) (ProbComp.eval (EApprox.encaps keys.1)) δ := by
    intro keys _
    simp only [E, EApprox, DHKEMParams.toWordKEM, dhkemApproxKEM, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    exact hSk.bind_left _
  have hEncEq :
      ProbComp.eval
          (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen valid A) false) =
        ProbComp.eval
          (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen valid A) true) := by
    simp only [kemEncDistExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
    peel_binds keys
    rw [dhkemToWordKEM_enc_eq_keyGen_pk p hg keys keys_mem]
  have hmain := ech_grease_adv_le E EApprox hKG hEnc sampleSS sampleKN ks aead echInfoOf
    sampleGreaseEnc ctLen valid hKnCap hKnSupp A
  simp only [Experiment.advantage, hEncEq, Game.advantage_self, add_zero] at hmain
  exact hmain.trans_eq (by ring)

/-! #### Dynamic-input and fixed-instance realizability helpers for the four GREASE reductions -/

/-- Uniform polynomial-time certificate for `echByteAlignedValid`, discharging the `hValid`
hypothesis of `isOraclePPTOn_echGreaseKemRed`, `isOraclePPTOn_echGreaseKdfRed_fixedInstance`, and
`isPPTOn_echGreaseEncRed`. -/
theorem computableInPolyTime_echByteAlignedValid :
    ComputableInPolyTime (fun p : List Bool × List Bool => echByteAlignedValid p.1 p.2)
      (encProd encBits encBits) encBool := by
  unfold echByteAlignedValid
  realize_ppt

/-- Dynamic-input oracle-PPT helper for `echGreaseKemRed` (bounds runtime polynomially in the
encoded `KEM.Challenge` word while holding fixed `ks`, `aead`, `echInfoOf`, and `valid` constant).
-/
theorem isOraclePPTOn_echGreaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (valid : List Bool → List Bool → Bool) (A : ECHGreaseAdv)
    (hEchInfo : ComputableInPolyTime echInfoOf encBits encBits)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encKEMChallengeBits encBool (echGreaseKemRed ks aead echInfoOf valid A) := by
  unfold echGreaseKemRed
  realize_ppt

/-- Fixed-instance finite-time fair-coin realizability helper for `echGreaseKdfRed`: falls short of
a uniform security-parameter PPT certificate because the singleton domain `encUnit` collapses the
polynomial step bound to a fixed constant for one frozen instance (tracked in `#18408` / `#5293`).
Exact `DHKEMParams.toWordKEM` cannot discharge `hKeyGen`/`hEncaps` unless `q - 1` is a power of
`2`; instantiate `E` with `dhkemApproxKEM p (Cslib.Crypto.sampleUnitZMod q w)` via
`ech_grease_dhkem_adv_le`. -/
theorem isOraclePPTOn_echGreaseKdfRed_fixedInstance
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfoOf : List Bool → List Bool) (valid : List Bool → List Bool → Bool) (knCap : ℕ)
    (A : ECHGreaseAdv)
    (hEchInfo : ComputableInPolyTime echInfoOf encBits encBits)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool (fun _ => echGreaseKdfRed E aead echInfoOf valid knCap A) := by
  unfold echGreaseKdfRed
  realize_ppt

/-- Fixed-instance finite-time fair-coin realizability helper for `(echGreaseAeadRed E A).choose`:
falls short of a uniform security-parameter PPT certificate because the singleton domain `encUnit`
collapses the polynomial step bound to a fixed constant for one frozen instance (tracked in
`#18408` / `#5293`). Exact `DHKEMParams.toWordKEM` cannot discharge `hKeyGen`/`hEncaps` unless
`q - 1` is a power of `2`; instantiate `E` with `dhkemApproxKEM p (Cslib.Crypto.sampleUnitZMod q w)`
via `ech_grease_dhkem_adv_le`. -/
theorem isPPTOn_echGreaseAeadRed_choose_fixedInstance
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (A : ECHGreaseAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose) :
    IsPPTOn encUnit encECHGreaseChoice (fun _ => (echGreaseAeadRed E A).choose) := by
  unfold echGreaseAeadRed
  realize_ppt

/-- Dynamic-input PPT helper for `(echGreaseAeadRed E A).guess` (bounds runtime polynomially in
`(state, ct)` while holding fixed `E` constant). -/
theorem isPPTOn_echGreaseAeadRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (A : ECHGreaseAdv)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsPPTOn (encProd encBits encBits) encBool
      (fun p => (echGreaseAeadRed E A).guess p.1 p.2) := by
  unfold echGreaseAeadRed
  realize_ppt

/-- Dynamic-input PPT helper for `echGreaseEncRed` (bounds runtime polynomially in `(pk, enc)`
while holding fixed `ctLen` and `valid` constant). -/
theorem isPPTOn_echGreaseEncRed
    (ctLen : ℕ → ℕ) (valid : List Bool → List Bool → Bool) (A : ECHGreaseAdv)
    (hCtLen : ComputableInPolyTime ctLen encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsPPTOn (encProd encBits encBits) encBool (fun p => echGreaseEncRed ctLen valid A p.1 p.2) := by
  unfold echGreaseEncRed
  realize_ppt

end Cslib.Crypto.Protocols.Handshake.ECH
