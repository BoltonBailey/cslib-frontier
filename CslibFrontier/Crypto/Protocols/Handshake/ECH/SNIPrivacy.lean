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

This module proves concrete game-hop security reductions and strict-PPT / strict oracle-PPT
efficiency certificates for the two confidentiality properties of TLS Encrypted Client Hello
(RFC 9849, March 2026), stacking directly onto `CslibFrontier.Crypto.Protocols.HPKE.BaseSecurity`
and `CslibFrontier.Crypto.Protocols.HPKE.Security`:

1. **Active SNI privacy / backend indistinguishability (`ech_sniPrivacy_adv_le_hpkeBase`,
   `ech_sniPrivacy_adv_le`):** translates any active two-stage ECH SNI adversary `A : ECHSniAdv`
   (querying the client-facing server's ECH trial-decryption oracle fixed to
   `echInfo = "tls ech\0" || ECHConfig`) via `echSniToHpkeAdv` into an `HPKEBaseCCAAdv`,
   establishing exact distribution equivalence with `HPKE.hpkeBaseIndCca2Experiment`, preserving
   the Phase-1 query bound (`isQueryBounded_echSniToHpkeAdv_choose`), stacking directly onto
   `HPKE.hpkeBase_indCca2_adv_le` (KEM-CCA + `2 * q₁ * γ` + KDF-PRF + AEAD-CCA), and proving
   strict oracle-PPT certificates (`isOraclePPTOn_echSniToHpkeAdv_choose`,
   `isOraclePPTOn_echSniToHpkeAdv_guess`).
2. **GREASE ECH indistinguishability (`ech_grease_adv_le`, `ech_grease_dhkem_adv_le`):**
   bounds any passive distinguisher between real ECH (RFC 9849 §6.1) and GREASE ECH
   (RFC 9849 §6.2.1) by four explicit reductions—KEM-CCA (`echGreaseKemRed`), KDF-PRF
   (`echGreaseKdfRed`), one-time AEAD `IND$-CPA` (`echGreaseAeadRed`), and KEM encapsulation
   pseudorandomness (`echGreaseEncRed`)—with strict-PPT / oracle-PPT efficiency certificates for
   all four. For RFC 9180 `DHKEMParams.toWordKEM`, `dhkemToWordKEM_enc_eq_keyGen_pk` proves that a
   real encapsulation is identically distributed to a fresh KEM public key, eliminating the fourth
   term (`ech_grease_dhkem_adv_le`).

## Scope

The theorems in this module are fixed-instance concrete reduction bounds (`Adv(A) ≤ ...`) paired
with uniform strict-PPT / strict oracle-PPT efficiency certificates for every explicit reduction;
they inherit the single-shot `SealBase` outer-AAD model boundary documented in
`CslibFrontier.Crypto.Protocols.Handshake.ECH.Games`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.ECH.echSniToHpkeAdv`: explicit reduction from active ECH SNI
  privacy to Base-mode HPKE `IND-CCA2`.
* `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseKemRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseKdfRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseAeadRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.echGreaseEncRed`: explicit GREASE ECH reductions to
  KEM-CCA, KDF-PRF, one-time AEAD `IND$-CPA`, and KEM encapsulation uniformity.

## Main results

* `Cslib.Crypto.Protocols.Handshake.ECH.eval_echSniPrivacy_eq_hpkeBase`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ech_sniPrivacy_adv_le_hpkeBase`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ech_sniPrivacy_adv_le`: active ECH SNI privacy / backend
  indistinguishability bounds stacked on `HPKE.hpkeBase_indCca2_adv_le`.
* `Cslib.Crypto.Protocols.Handshake.ECH.isQueryBounded_echSniToHpkeAdv_choose`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echSniToHpkeAdv_choose`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echSniToHpkeAdv_guess`: query-count
  preservation and strict oracle-PPT certificates for `echSniToHpkeAdv`.
* `Cslib.Crypto.Protocols.Handshake.ECH.ech_grease_adv_le`,
  `Cslib.Crypto.Protocols.Handshake.ECH.dhkemToWordKEM_enc_eq_keyGen_pk`,
  `Cslib.Crypto.Protocols.Handshake.ECH.ech_grease_dhkem_adv_le`: GREASE ECH indistinguishability
  reduction bounds for arbitrary KEMs and exact 3-term specialization to RFC 9180 `DHKEM`.
* `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echGreaseKemRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isOraclePPTOn_echGreaseKdfRed`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isPPTOn_echGreaseAeadRed_choose`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isPPTOn_echGreaseAeadRed_guess`,
  `Cslib.Crypto.Protocols.Handshake.ECH.isPPTOn_echGreaseEncRed`: strict-PPT / oracle-PPT
  efficiency certificates for all four GREASE reductions.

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
open scoped NNReal

/-! ### 1. Active SNI Privacy / Backend Indistinguishability Reduction to Base-Mode HPKE -/

/-- Stateless forwarding handler lifting each ECH trial-decryption query `(enc, outerAAD, ct)` into
a Base-mode HPKE decryption query `(enc, echInfo, outerAAD, ct)` capped at `q.ct.length + pad + 1`
bits. -/
private def echSniForwardHandler (echInfo : List Bool) (pad : ℕ) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let q := decECHSniQuery.decode req.2
  List.take (q.ct.length + pad + 1) <$>
    ProbOracleComp.query ((), encHPKEBaseQuery ⟨q.enc, echInfo, q.outerAAD, q.ct⟩)

/-- **Explicit active ECH SNI-privacy reduction to Base-mode HPKE `IND-CCA2`:** forwards every
ECH trial-decryption query `(enc, outerAAD, ct)` to the HPKE `OpenBase` oracle with `info` fixed
to `echInfo = "tls ech\0" || ECHConfig`, and embeds `echInfo` into `HPKEBaseChoice.info`. -/
noncomputable def echSniToHpkeAdv (echInfo : List Bool) (pad : ℕ) (A : ECHSniAdv) :
    HPKEBaseCCAAdv where
  choose pk := do
    let c ← OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (echSniForwardHandler echInfo pad))
      (A.choose pk)
    return ⟨c.inner₀, c.inner₁, echInfo, c.outerAAD, c.state⟩
  guess state encStar ctStar :=
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (echSniForwardHandler echInfo pad))
      (A.guess state encStar ctStar)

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
    (echInfo : List Bool) (validInner : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : ECHSniAdv) (bit : Bool) :
    ProbComp.eval (echSniPrivacyExperiment E ks aead echInfo validInner A bit) =
      ProbComp.eval (hpkeBaseIndCca2Experiment E ks aead validInner
        (echSniToHpkeAdv echInfo pad A) bit) := by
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
    · simp only [↓reduceIte, ProbComp.eval_bind, runWith_norm, pmf_norm]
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
theorem isQueryBounded_echSniToHpkeAdv_choose (echInfo : List Bool) (pad : ℕ) (A : ECHSniAdv)
    {pk : List Bool} {q₁ : ℕ} (hQ₁ : (A.choose pk).IsQueryBounded q₁) :
    ((echSniToHpkeAdv echInfo pad A).choose pk).IsQueryBounded q₁ := by
  dsimp only [echSniToHpkeAdv]
  refine (hQ₁.interpret fun
    | .inl m => ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)
    | .inr req => by
      simp only [OracleComp.sumHandler, echSniForwardHandler, Sum.elim_inr,
        OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- **Active ECH SNI privacy reduction to Base-mode HPKE `IND-CCA2`:** the SNI distinguishing
advantage of any active adversary `A` is bounded by the Base-mode HPKE `IND-CCA2` advantage of
`echSniToHpkeAdv echInfo pad A`. -/
theorem ech_sniPrivacy_adv_le_hpkeBase
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (validInner : List Bool → List Bool → Bool) {pad : ℕ}
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : ECHSniAdv) :
    Experiment.advantage
        (echSniPrivacyExperiment E ks aead echInfo validInner A false)
        (echSniPrivacyExperiment E ks aead echInfo validInner A true) ≤
      Experiment.advantage
        (hpkeBaseIndCca2Experiment E ks aead validInner (echSniToHpkeAdv echInfo pad A) false)
        (hpkeBaseIndCca2Experiment E ks aead validInner (echSniToHpkeAdv echInfo pad A) true) := by
  simp only [Experiment.advantage,
    eval_echSniPrivacy_eq_hpkeBase E ks aead echInfo validInner hPtLen A]
  exact le_rfl

/-- **Headline ECH SNI privacy / backend indistinguishability bound (RFC 9849 §§6.1, 7.1, 10.1):**
stacks `ech_sniPrivacy_adv_le_hpkeBase` directly onto `HPKE.hpkeBase_indCca2_adv_le`, decomposing
active ECH SNI privacy into KEM-CCA, Phase-1 encapsulation guessing (`2 * q₁ * γ`), KDF-PRF, and
one-time AEAD-CCA advantages. -/
theorem ech_sniPrivacy_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (validInner : List Bool → List Bool → Bool)
    {ssLen knCap pad q₁ : ℕ} {γ : ℝ≥0}
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (A : ECHSniAdv) (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁) :
    let B := echSniToHpkeAdv echInfo pad A
    Experiment.advantage
        (echSniPrivacyExperiment E ks aead echInfo validInner A false)
        (echSniPrivacyExperiment E ks aead echInfo validInner A true) ≤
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
  exact (ech_sniPrivacy_adv_le_hpkeBase E ks aead echInfo validInner hPtLen A).trans
    (hpkeBase_indCca2_adv_le E hCorr sampleSS sampleKN ks aead validInner B
      (fun pk => isQueryBounded_echSniToHpkeAdv_choose echInfo pad A (hQ₁ pk))
      hEncGuess hSSLen hKnCap hKnSupp hPtLen)

/-! #### Strict oracle-PPT certificates for `echSniToHpkeAdv` -/

/-- **Strict oracle-PPT certificate for `(echSniToHpkeAdv echInfo pad A).choose`.** -/
theorem isOraclePPTOn_echSniToHpkeAdv_choose (echInfo : List Bool) (pad : ℕ) (A : ECHSniAdv)
    (hChoose : IsOraclePPTOn encBits encECHSniChoice A.choose) :
    IsOraclePPTOn encBits encHPKEBaseChoice (echSniToHpkeAdv echInfo pad A).choose := by
  unfold echSniToHpkeAdv echSniForwardHandler
  realize_oracle_ppt

/-- **Strict oracle-PPT certificate for `(echSniToHpkeAdv echInfo pad A).guess`.** -/
theorem isOraclePPTOn_echSniToHpkeAdv_guess (echInfo : List Bool) (pad : ℕ) (A : ECHSniAdv)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encTripleBits encBool
      (fun p => (echSniToHpkeAdv echInfo pad A).guess p.1 p.2.1 p.2.2) := by
  unfold echSniToHpkeAdv echSniForwardHandler
  realize_oracle_ppt

/-! ### 2. GREASE ECH Indistinguishability Reductions (RFC 9849 §§6.2.1, 10.10.4) -/

/-- **Explicit GREASE-to-KEM reduction (0 decryption queries):** given KEM challenge
`ch = (pk, enc*, ss_chal)`, runs `A.choose pk`, derives `(k, n) := ks ch.key echInfo`, seals
`choice.inner`, and returns `A.guess choice.state ch.ct ct`. -/
noncomputable def echGreaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (A : ECHGreaseAdv)
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) : FunctionOracleComp Unit Bool := do
  let choice ← ProbOracleComp.sample (A.choose ch.pk)
  let kn := ks ch.key echInfo
  let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
  ProbOracleComp.sample (A.guess choice.state ch.ct ct)

/-- **Explicit GREASE-to-KDF-PRF reduction (1 query at `echInfo`):** generates `(pk, sk)`, runs
`A.choose pk` and `E.encaps pk`, queries the KDF-PRF oracle at `echInfo` (capped at `knCap` bits),
seals `choice.inner`, and returns `A.guess choice.state encOut.1 ct`. -/
noncomputable def echGreaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (knCap : ℕ) (A : ECHGreaseAdv) : FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample (A.choose keys.1)
  let encOut ← ProbOracleComp.sample (E.encaps keys.1)
  let raw ← List.take knCap <$> ProbOracleComp.query ((), echInfo)
  let kn := (Decoder.pair Decoder.bits Decoder.bits).decode raw
  let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
  ProbOracleComp.sample (A.guess choice.state encOut.1 ct)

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
`A.choose pk`, samples a uniform GREASE payload of length `ctLen choice.inner.length`, and runs
`A.guess choice.state enc payG`. -/
noncomputable def echGreaseEncRed (ctLen : ℕ → ℕ) (A : ECHGreaseAdv)
    (pk enc : List Bool) : ProbComp Bool := do
  let choice ← A.choose pk
  let payG ← BitString.sampleList (ctLen choice.inner.length)
  A.guess choice.state enc payG

/-- Hybrid 1 for GREASE indistinguishability: real `enc`, independent `ss ← sampleSS`. -/
private noncomputable def greaseHybrid1
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (A : ECHGreaseAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← A.choose keys.1
  let encOut ← E.encaps keys.1
  let ss ← sampleSS
  let kn := ks ss echInfo
  let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
  A.guess choice.state encOut.1 ct

/-- Hybrid 2 for GREASE indistinguishability: real `enc`, independent `(k, n) ← sampleKN`. -/
private noncomputable def greaseHybrid2
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (A : ECHGreaseAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← A.choose keys.1
  let encOut ← E.encaps keys.1
  let kn ← sampleKN
  let ct := aead.encrypt kn.1 choice.inner choice.outerAAD kn.2
  A.guess choice.state encOut.1 ct

/-- Hybrid 3 for GREASE indistinguishability: real `enc`, uniform GREASE `payG`. -/
private noncomputable def greaseHybrid3
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ctLen : ℕ → ℕ) (A : ECHGreaseAdv) : Experiment := do
  let keys ← E.keyGen
  let choice ← A.choose keys.1
  let encOut ← E.encaps keys.1
  let payG ← BitString.sampleList (ctLen choice.inner.length)
  A.guess choice.state encOut.1 payG

/-- **Headline GREASE ECH indistinguishability bound (RFC 9849 §§6.2.1, 10.10.4):**
distinguishing real ECH from GREASE ECH is bounded by the sum of KEM-CCA, KDF-PRF, one-time AEAD
`IND$-CPA`, and KEM encapsulation-distribution advantages across the four explicit reductions
`echGreaseKemRed`, `echGreaseKdfRed`, `echGreaseAeadRed`, and `echGreaseEncRed`. -/
theorem ech_grease_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (sampleGreaseEnc : ProbComp (List Bool)) (ctLen : ℕ → ℕ)
    {knCap : ℕ}
    (hKnCap : ∀ ss, (encProd encBits encBits (ks ss echInfo)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (A : ECHGreaseAdv) :
    Experiment.advantage
        (echGreaseExperiment E ks aead echInfo sampleGreaseEnc ctLen A false)
        (echGreaseExperiment E ks aead echInfo sampleGreaseEnc ctLen A true) ≤
      Experiment.advantage
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfo A) false)
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfo A) true) +
      Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN (echGreaseKdfRed E aead echInfo knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN (echGreaseKdfRed E aead echInfo knCap A) true) +
      Experiment.advantage
          (aeadIndDollarExperiment aead sampleKN ctLen (echGreaseAeadRed E A) false)
          (aeadIndDollarExperiment aead sampleKN ctLen (echGreaseAeadRed E A) true) +
      Experiment.advantage
          (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen A) false)
          (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen A) true) := by
  game_trans [ProbComp.eval (greaseHybrid1 E sampleSS ks aead echInfo A),
    ProbComp.eval (greaseHybrid2 E sampleKN aead A),
    ProbComp.eval (greaseHybrid3 E ctLen A)]
  on_goal 5 => exact le_rfl
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
    · simp only [echGreaseExperiment, kemIndCcaExperiment, echGreaseKemRed, Bool.false_eq_true,
        ↓reduceIte, runWith_norm, pmf_norm]
      pmf_swap
    · simp only [greaseHybrid1, kemIndCcaExperiment, echGreaseKemRed, ↓reduceIte,
        runWith_norm, pmf_norm]
      pmf_swap
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
    · simp only [greaseHybrid1, kdfPrfExperiment, echGreaseKdfRed, Bool.false_eq_true,
        ↓reduceIte, runWith_norm, pmf_norm, List.take_of_length_le (hKnCap _),
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
      pmf_swap
    · simp only [greaseHybrid2, kdfPrfExperiment, echGreaseKdfRed, ↓reduceIte,
        ProbOracleComp.eval_runState, eval_cachedSamplerOracle, runWith_norm, cachedDistOracle,
        Cslib.memoize, List.lookup_nil, pmf_norm]
      peel_binds keys choice encOut kn
      rw [List.take_of_length_le (hKnSupp kn kn_mem),
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
    · simp only [greaseHybrid2, aeadIndDollarExperiment, echGreaseAeadRed, Bool.false_eq_true,
        ↓reduceIte, pmf_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    · simp only [greaseHybrid3, aeadIndDollarExperiment, echGreaseAeadRed, ↓reduceIte,
        pmf_norm, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  · refine le_of_eq (congrArg₂ Game.advantage ?_ ?_)
    · simp only [greaseHybrid3, kemEncDistExperiment, echGreaseEncRed, Bool.false_eq_true,
        ↓reduceIte, pmf_norm]
      pmf_swap
    · simp only [echGreaseExperiment, kemEncDistExperiment, echGreaseEncRed, ↓reduceIte,
        pmf_norm]
      pmf_swap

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

/-- **3-term GREASE ECH indistinguishability for RFC 9180 `DHKEM`:** when GREASE samples a fresh
valid `DHKEM` public key (`Prod.fst <$> p.toWordKEM.keyGen`, RFC 9849 §6.2.1), the encapsulation
distribution gap vanishes identically, leaving only KEM-CCA + KDF-PRF + AEAD `IND$-CPA`. -/
theorem ech_grease_dhkem_adv_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (ctLen : ℕ → ℕ) {knCap : ℕ}
    (hKnCap : ∀ ss, (encProd encBits encBits (ks ss echInfo)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (A : ECHGreaseAdv) :
    let E := p.toWordKEM
    let sampleGreaseEnc := Prod.fst <$> E.keyGen
    Experiment.advantage
        (echGreaseExperiment E ks aead echInfo sampleGreaseEnc ctLen A false)
        (echGreaseExperiment E ks aead echInfo sampleGreaseEnc ctLen A true) ≤
      Experiment.advantage
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfo A) false)
          (kemIndCcaExperiment E sampleSS (echGreaseKemRed ks aead echInfo A) true) +
      Experiment.advantage
          (kdfPrfExperiment ks sampleSS sampleKN (echGreaseKdfRed E aead echInfo knCap A) false)
          (kdfPrfExperiment ks sampleSS sampleKN (echGreaseKdfRed E aead echInfo knCap A) true) +
      Experiment.advantage
          (aeadIndDollarExperiment aead sampleKN ctLen (echGreaseAeadRed E A) false)
          (aeadIndDollarExperiment aead sampleKN ctLen (echGreaseAeadRed E A) true) := by
  intro E sampleGreaseEnc
  have hEncEq :
      ProbComp.eval (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen A) false) =
        ProbComp.eval (kemEncDistExperiment E sampleGreaseEnc (echGreaseEncRed ctLen A) true) := by
    simp only [kemEncDistExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
    peel_binds keys
    rw [dhkemToWordKEM_enc_eq_keyGen_pk p hg keys keys_mem]
  simpa only [Experiment.advantage, hEncEq, Game.advantage_self, add_zero] using
    ech_grease_adv_le E sampleSS sampleKN ks aead echInfo sampleGreaseEnc ctLen hKnCap hKnSupp A

/-! #### Strict-PPT and strict oracle-PPT certificates for all four GREASE reductions -/

/-- **Strict oracle-PPT certificate for `echGreaseKemRed`.** -/
theorem isOraclePPTOn_echGreaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (A : ECHGreaseAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encKEMChallengeBits encBool (echGreaseKemRed ks aead echInfo A) := by
  unfold echGreaseKemRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `echGreaseKdfRed`.** -/
theorem isOraclePPTOn_echGreaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (echInfo : List Bool) (knCap : ℕ) (A : ECHGreaseAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool (fun _ => echGreaseKdfRed E aead echInfo knCap A) := by
  unfold echGreaseKdfRed
  realize_ppt

/-- **Strict-PPT certificate for `(echGreaseAeadRed E A).choose`.** -/
theorem isPPTOn_echGreaseAeadRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (A : ECHGreaseAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose) :
    IsPPTOn encUnit encECHGreaseChoice (fun _ => (echGreaseAeadRed E A).choose) := by
  unfold echGreaseAeadRed
  realize_ppt

/-- **Strict-PPT certificate for `(echGreaseAeadRed E A).guess`.** -/
theorem isPPTOn_echGreaseAeadRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (A : ECHGreaseAdv)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsPPTOn (encProd encBits encBits) encBool
      (fun p => (echGreaseAeadRed E A).guess p.1 p.2) := by
  unfold echGreaseAeadRed
  realize_ppt

/-- **Strict-PPT certificate for `echGreaseEncRed`.** -/
theorem isPPTOn_echGreaseEncRed
    (ctLen : ℕ → ℕ) (A : ECHGreaseAdv)
    (hCtLen : ComputableInPolyTime ctLen encUnary encUnary)
    (hChoose : IsPPTOn encBits encECHGreaseChoice A.choose)
    (hGuess : IsPPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsPPTOn (encProd encBits encBits) encBool (fun p => echGreaseEncRed ctLen A p.1 p.2) := by
  unfold echGreaseEncRed
  realize_ppt

end Cslib.Crypto.Protocols.Handshake.ECH
