/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.KDFControl
public import CslibFrontier.Crypto.Computational.KurosawaDesmedt
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Security and Sharpness for Kurosawa–Desmedt KEM

This module equips `CslibFrontier.Crypto.Computational.KurosawaDesmedt` with finite-control
concrete `(tapes, states, profile, ε)` security transfers, asymptotic recovery, and concrete
refutation witnesses:

1. **Concrete predicates and statistical slack:**
   Defines `WithinChallengeControl` alongside `PrimeOrderGroupFamily.WithinDDHControl`,
   `PrimeOrderGroupFamily.WithinKDFControl`, and `WithinDistinguisherControl`, plus the statistical
   slack terms `kdRawSlack` (`(F.order (d n))⁻¹ + 13 / 2 ^ n`) and `kdKemSlack`
   (`(F.order (d n))⁻¹ + 16 / 2 ^ n`).
2. **Finite-control reduction overheads (`prepareControlProfile`, `samplePrepareControlProfile`):**
   Derives explicit fixed work-tape, control-state, and polynomial step-schedule overheads via
   `ControlTime.exists_withinControlProfile_prepare` (`wordToChallengeAdv`) and
   `ControlTime.exists_withinControlProfile_samplePrepare` (`kdCPAToDDH`, `kdCPAToDDHRand`,
   `kdRandToKDF`).
3. **Concrete `Game.IndistinguishableWithin` transfers and asymptotic recovery:**
   Lifts concrete `WithinDDHControl` and `PrimeOrderGroupFamily.WithinKDFControl` bounds to
   `kdRawIdealGame` (`kdRaw_indistinguishableWithin_of_control`) and `Encryption.kemIdealGame`
   (`kdEncapsProb_indistinguishableWithin_of_control`), exposing explicit
   `prepareControlProfile` / `samplePrepareControlProfile` overhead tuples, and recovers asymptotic
   raw IND-CPA (`kdRawKEM_indcpa_of_controlWithin`) and `Encryption.KEMINDCPA`
   (`kemINDCPA_kdEncapsProb_of_controlWithin`) via `ddh_of_controlWithin` and
   `kdf_of_controlWithin`.
4. **Concrete sharpness and failure witnesses:**
   * `PrimeOrderGroupFamily.constKdfKEMDistinguisher`: distinguishes a degenerate constant key
     extractor `H` from uniform `k`-bit keys in `Encryption.kemRealGame` vs.
     `Encryption.kemIdealGame` with exact advantage `1 - 1 / 2 ^ k`
     (`advantage_kemGame_constExtract_eq`), refuting `Game.IndistinguishableWithin` at an explicit
     polynomially bounded finite-control profile `B` for every error bound strictly below
     `1 - 1 / 2 ^ k` (`not_kemEncapsProb_indistinguishableWithin_of_constExtract`).
   * `kdZeroCiphertextAdv`: detects `u₁ = 0 ∧ key = 0` in `(kdKEM F d tagFn).cpaExperiment` with
     exact advantage `(F.order d)⁻¹ - (F.order d)⁻¹ * (F.order d)⁻¹ > 0`
     (`advantage_kdKEM_zeroCiphertext_eq`), witnessing that the `(F.order d)⁻¹` group-order loss in
     `advantage_kdKEM_cpaExperiment_le` is unavoidable at finite prime orders.

## Main definitions

* `Cslib.Crypto.KurosawaDesmedt.WithinChallengeControl`: finite-control `ControlProfile`
  admissibility predicate for `ChallengeAdversary F`.
* `Cslib.Crypto.KurosawaDesmedt.kdRawSlack`, `Cslib.Crypto.KurosawaDesmedt.kdKemSlack`: concrete
  statistical loss surfaces of the raw and KDF-derived KEM reductions.
* `Cslib.Crypto.KurosawaDesmedt.kdZeroCiphertextAdv`: explicit uniform strict-PPT boundary-order
  challenge adversary (reusing `PrimeOrderGroupFamily.constKdfKEMDistinguisher` for constant-KDF
  refutation).

## Main results

* `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_wordToChallengeAdv`,
  `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_kdCPAToDDH`,
  `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_kdCPAToDDHRand`,
  `Cslib.Crypto.KurosawaDesmedt.exists_withinControlProfile_kdRandToKDF`: finite-control reduction
  overhead lifts.
* `Cslib.Crypto.KurosawaDesmedt.kdRaw_indistinguishableWithin_of_control`,
  `Cslib.Crypto.KurosawaDesmedt.kdEncapsProb_indistinguishableWithin_of_control`: concrete
  `WithinDistinguisherControl` IND-CPA security transfers.
* `Cslib.Crypto.KurosawaDesmedt.kdRawKEM_indcpa_of_controlWithin`,
  `Cslib.Crypto.KurosawaDesmedt.kemINDCPA_kdEncapsProb_of_controlWithin`: asymptotic recovery from
  negligible finite-control bounds.
* `Cslib.Crypto.KurosawaDesmedt.advantage_kemGame_constExtract_eq`,
  `Cslib.Crypto.KurosawaDesmedt.not_kemEncapsProb_indistinguishableWithin_of_constExtract`,
  `Cslib.Crypto.KurosawaDesmedt.advantage_kdKEM_zeroCiphertext_eq`: exact constant-extractor and
  finite-order sharpness witnesses.

## References

* [K. Kurosawa, Y. Desmedt, *A New Paradigm of Hybrid Encryption Scheme*, CRYPTO 2004]
  [KurosawaDesmedt2004] (primary-source locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 12.5.2 (pp. 487–488).
-/

public section

namespace Cslib.Crypto.KurosawaDesmedt

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal

/-! ### Finite-control predicates and concrete slack bounds -/

/-- A `ChallengeAdversary F` runs within finite-control profile `B` on `encChallengeInput F`. -/
abbrev WithinChallengeControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : ChallengeAdversary F) : Prop :=
  WithinControlProfile (encChallengeInput F) encBool n B fun x =>
    adversary x.secParam x.groupParameters ⟨x.pk, x.ct, x.key⟩

/-- Concrete statistical error `(F.order (d n))⁻¹ + 13 / 2 ^ n` of
`advantage_kdRawEncapsProb_le`. -/
@[expose] noncomputable def kdRawSlack (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) :
    ℝ≥0 :=
  (F.order (d n) : ℝ≥0)⁻¹ + 13 / 2 ^ n

/-- Concrete statistical error `(F.order (d n))⁻¹ + 16 / 2 ^ n` of
`advantage_kemGame_kdEncapsProb_le`. -/
@[expose] noncomputable def kdKemSlack (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) :
    ℝ≥0 :=
  (F.order (d n) : ℝ≥0)⁻¹ + 16 / 2 ^ n

/-! ### Finite-control reduction runtime bounds -/

section ReductionControl

variable (F : PrimeOrderGroupFamily)

/-- Explicit finite-control bound for `wordToChallengeAdv F extract`: fixed overheads
`(kGlue, sGlue, c, d)` lift any `WithinDistinguisherControl` distinguisher `D` to
`WithinChallengeControl F` at `prepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_wordToChallengeAdv
    {extract : F.Desc × List Bool → List Bool}
    (hextract : ComputableInPolyTime extract (encProd F.encDesc encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinChallengeControl F n (prepareControlProfile kGlue sGlue c d B)
          (wordToChallengeAdv F extract D) := by
  let prep : ChallengeInput F → ℕ × List Bool := fun z =>
    (z.secParam, Encryption.encKEMChallenge
      (encPublicKeyWords z.pk.toWords,
        (extract (z.groupParameters, F.encode z.groupParameters z.key),
          encCiphertextWords z.ct.toWords)))
  have hprep : ComputableInPolyTime prep (encChallengeInput F) (encProd encUnary encBits) := by
    realize_ppt [prep, Encryption.encKEMChallenge]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_prepare hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD =>
    (h n B (fun p => D p.1 p.2) hD).congr fun x => by
      simp only [wordToChallengeAdv, prep]⟩

/-- Explicit finite-control bound for `kdCPAToDDH F (tagOfNat F tagNat)`: fixed overheads
`(kGlue, sGlue, c, d)` lift any `WithinChallengeControl F` adversary `A` to `WithinDDHControl F`
at `samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_kdCPAToDDH
    {tagNat : F.Desc × List Bool × List Bool → ℕ}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ChallengeAdversary F),
        WithinChallengeControl F n B A →
        WithinDDHControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (kdCPAToDDH F (tagOfNat F tagNat) A) := by
  let prep : F.DDHInput × SecretKeyNat → ChallengeInput F := fun p =>
    { secParam := p.1.secParam, groupParameters := p.1.groupParameters,
      pk := publicKey (p.2.toSecretKey p.1.groupParameters) p.1.leftPublic,
      ct := ⟨p.1.rightPublic, p.1.candidateShared⟩,
      key := decaps (tagOfNat F tagNat p.1.groupParameters)
        (p.2.toSecretKey p.1.groupParameters) ⟨p.1.rightPublic, p.1.candidateShared⟩ }
  have hx := ComputableInPolyTime.fst F.encDDHInput encSecretKeyNat
  have hsk := ComputableInPolyTime.snd F.encDDHInput encSecretKeyNat
  have hprep : ComputableInPolyTime prep
      (encProd F.encDDHInput encSecretKeyNat) (encChallengeInput F) :=
    encChallengeInput_mk_polyTime F (by fun_prop) (by fun_prop)
      (computableInPolyTime_pk_of_ddh F hx hsk) (computableInPolyTime_ct_of_ddh F hx)
      (computableInPolyTime_key_of_ddh F htag hx hsk)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ :=
    exists_withinControlProfile_samplePrepare (isPPTOn_sampleSecretKeyNatProb_ddh F) hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA =>
    (h n B (fun c => A c.secParam c.groupParameters ⟨c.pk, c.ct, c.key⟩) hA).congr fun x => by
      simp only [kdCPAToDDH, sampleSecretKeyProb, prep, pmf_norm, Function.comp_def]⟩

/-- Explicit finite-control bound for `kdCPAToDDHRand F`: fixed overheads `(kGlue, sGlue, c, d)`
lift any `WithinChallengeControl F` adversary `A` to `WithinDDHControl F` at
`samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_kdCPAToDDHRand :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ChallengeAdversary F),
        WithinChallengeControl F n B A →
        WithinDDHControl F n (samplePrepareControlProfile kGlue sGlue c d B)
          (kdCPAToDDHRand F A) := by
  let samp : F.DDHInput → ProbComp (SecretKeyNat × ℕ) := fun x => do
    let sk ← sampleSecretKeyNatProb F x.secParam x.groupParameters
    let ζ ← F.sampleExp x.secParam x.groupParameters
    return (sk, ζ)
  have hsampPPT : IsPPTOn F.encDDHInput (encProd encSecretKeyNat encNat) samp := by
    realize_ppt [samp, sampleSecretKeyNatProb]
  let prep : F.DDHInput × (SecretKeyNat × ℕ) → ChallengeInput F := fun p =>
    { secParam := p.1.secParam, groupParameters := p.1.groupParameters,
      pk := publicKey (p.2.1.toSecretKey p.1.groupParameters) p.1.leftPublic,
      ct := ⟨p.1.rightPublic, p.1.candidateShared⟩,
      key := (p.2.2 : ZMod (F.order p.1.groupParameters)) • F.generator p.1.groupParameters }
  have hx := ComputableInPolyTime.fst F.encDDHInput (encProd encSecretKeyNat encNat)
  have hsk : ComputableInPolyTime (fun p : F.DDHInput × SecretKeyNat × ℕ => p.2.1)
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) encSecretKeyNat := by
    fun_prop
  have hkey : ComputableInPolyTime
      (fun p : F.DDHInput × SecretKeyNat × ℕ => F.encode p.1.groupParameters (prep p).key)
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : F.DDHInput × SecretKeyNat × ℕ =>
        F.smul (p.1.groupParameters, p.2.2,
          F.encode p.1.groupParameters (F.generator p.1.groupParameters)))
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) encBits).of_enc_eq fun p =>
      (F.smul_encode _ _ _).symm
  have hprep : ComputableInPolyTime prep
      (encProd F.encDDHInput (encProd encSecretKeyNat encNat)) (encChallengeInput F) :=
    encChallengeInput_mk_polyTime F (by fun_prop) (by fun_prop)
      (computableInPolyTime_pk_of_ddh F hx hsk) (computableInPolyTime_ct_of_ddh F hx) hkey
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_samplePrepare hsampPPT hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA =>
    (h n B (fun c => A c.secParam c.groupParameters ⟨c.pk, c.ct, c.key⟩) hA).congr fun x => by
      simp only [kdCPAToDDHRand, samp, sampleSecretKeyProb, prep, pmf_norm, Function.comp_def]⟩

/-- Explicit finite-control bound for `kdRandToKDF F`: fixed overheads `(kGlue, sGlue, c, d)` lift
any `WithinDistinguisherControl` distinguisher `D` to `WithinKDFControl F` at
`samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_kdRandToKDF :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinKDFControl F n (samplePrepareControlProfile kGlue sGlue c d B) (kdRandToKDF F D) := by
  let samp : F.KDFInput → ProbComp (SecretKeyNat × ℕ) := fun x => do
    let sk ← sampleSecretKeyNatProb F x.secParam x.groupParameters
    let r ← F.sampleExp x.secParam x.groupParameters
    return (sk, r)
  have hsampPPT : IsPPTOn F.encKDFInput (encProd encSecretKeyNat encNat) samp := by
    realize_ppt [samp, sampleSecretKeyNatProb]
  let prep : F.KDFInput × (SecretKeyNat × ℕ) → ℕ × List Bool := fun p =>
    let d := p.1.groupParameters
    let u := p.1.leftPublic
    let pk := encodePublicKey F d (F.encode d u) p.2.1
    let u₁ := F.smul (d, p.2.2, F.encode d (F.generator d))
    let u₂ := F.smul (d, p.2.2, F.encode d u)
    (p.1.secParam, Encryption.encKEMChallenge (pk, (p.1.key, encCiphertextWords ⟨u₁, u₂⟩)))
  have hprep : ComputableInPolyTime prep
      (encProd F.encKDFInput (encProd encSecretKeyNat encNat)) (encProd encUnary encBits) := by
    realize_ppt [prep, encodePublicKey, Encryption.encKEMChallenge]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ := exists_withinControlProfile_samplePrepare hsampPPT hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B D hD =>
    (h n B (fun p => D p.1 p.2) hD).congr fun x => by
      simp only [kdRandToKDF, samp, prep, pmf_norm]⟩

end ReductionControl

/-! ### Concrete IND-CPA transfers and asymptotic recovery -/

/-- **Concrete finite-control raw IND-CPA transfer**: lifts concrete `WithinDDHControl F` security
`εDDH` along an arbitrary polynomial-time key-extraction map `extract` to concrete
`WithinDistinguisherControl` security between `Encryption.kemRealGame` and `kdRawIdealGame`, with
explicit reduction overheads `(kW, sW, cW, dW, k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` and statistical
slack `kdRawSlack F d n`. -/
theorem kdRaw_indistinguishableWithin_of_control {F : PrimeOrderGroupFamily}
    {tagNat : F.Desc × List Bool × List Bool → ℕ}
    {extract : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hextract : ComputableInPolyTime extract (encProd F.encDesc encBits) encBits)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH) :
    ∃ kW sW cW dW k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ,
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat extract d) D n))
        (fun D n => ProbComp.eval (kdRawIdealGame F tagNat extract d D n))
        WithinDistinguisherControl
        (fun n B =>
          εDDH n (samplePrepareControlProfile k₁ s₁ c₁ d₁
            (prepareControlProfile kW sW cW dW B)) +
          εDDH n (samplePrepareControlProfile k₂ s₂ c₂ d₂
            (prepareControlProfile kW sW cW dW B)) +
          kdRawSlack F d n) := by
  obtain ⟨kW, sW, cW, dW, -, -, hW⟩ := exists_withinControlProfile_wordToChallengeAdv F hextract
  obtain ⟨k₁, s₁, c₁, d₁, -, -, h₁⟩ := exists_withinControlProfile_kdCPAToDDH F htag
  obtain ⟨k₂, s₂, c₂, d₂, -, -, h₂⟩ := exists_withinControlProfile_kdCPAToDDHRand F
  refine ⟨kW, sW, cW, dW, k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, fun n B D hD => ?_⟩
  have hbound := advantage_kdRawEncapsProb_le F tagNat extract d D n
  have hddh₁ := hDDH n _ _ (h₁ n _ _ (hW n B D hD))
  have hddh₂ := hDDH n _ _ (h₂ n _ _ (hW n B D hD))
  calc Game.advantage _ _
      ≤ _ := hbound
    _ ≤ εDDH n (samplePrepareControlProfile k₁ s₁ c₁ d₁ (prepareControlProfile kW sW cW dW B)) +
          εDDH n (samplePrepareControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile kW sW cW dW B)) +
          kdRawSlack F d n := by
        rw [add_assoc _ (F.order (d n) : ℝ≥0)⁻¹]
        exact add_le_add (add_le_add hddh₁ hddh₂) le_rfl

/-- **Concrete finite-control `KEMINDCPA` transfer**: lifts concrete `WithinDDHControl F` (`εDDH`)
and `WithinKDFControl F` (`εKDF`) bounds to concrete `WithinDistinguisherControl` security between
`Encryption.kemRealGame` and `Encryption.kemIdealGame`, with explicit reduction overheads
`(kW, sW, cW, dW, k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃)` and statistical slack
`kdKemSlack F d n`. -/
theorem kdEncapsProb_indistinguishableWithin_of_control {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} {tagNat : F.Desc × List Bool × List Bool → ℕ}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {εDDH εKDF : ℕ → ControlProfile → ℝ≥0}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun m => PMF.pure (d m)) H)
      (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen) (WithinKDFControl F) εKDF) :
    ∃ kW sW cW dW k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat H d) D n))
        (fun D n => ProbComp.eval (Encryption.kemIdealGame keyLen (kdKeyGenProb F d)
          (kdEncapsProb F tagNat H d) D n))
        WithinDistinguisherControl
        (fun n B =>
          εDDH n (samplePrepareControlProfile k₁ s₁ c₁ d₁
            (prepareControlProfile kW sW cW dW B)) +
          εDDH n (samplePrepareControlProfile k₂ s₂ c₂ d₂
            (prepareControlProfile kW sW cW dW B)) +
          εKDF n (samplePrepareControlProfile k₃ s₃ c₃ d₃ B) +
          kdKemSlack F d n) := by
  obtain ⟨kW, sW, cW, dW, -, -, hW⟩ := exists_withinControlProfile_wordToChallengeAdv F hH
  obtain ⟨k₁, s₁, c₁, d₁, -, -, h₁⟩ := exists_withinControlProfile_kdCPAToDDH F htag
  obtain ⟨k₂, s₂, c₂, d₂, -, -, h₂⟩ := exists_withinControlProfile_kdCPAToDDHRand F
  obtain ⟨k₃, s₃, c₃, d₃, -, -, h₃⟩ := exists_withinControlProfile_kdRandToKDF F
  refine ⟨kW, sW, cW, dW, k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, fun n B D hD => ?_⟩
  have hbound := advantage_kemGame_kdEncapsProb_le F keyLen tagNat H d D n
  have hddh₁ := hDDH n _ _ (h₁ n _ _ (hW n B D hD))
  have hddh₂ := hDDH n _ _ (h₂ n _ _ (hW n B D hD))
  have hkdf := hKDF n _ _ (h₃ n B D hD)
  calc Game.advantage _ _
      ≤ _ := hbound
    _ ≤ εDDH n (samplePrepareControlProfile k₁ s₁ c₁ d₁ (prepareControlProfile kW sW cW dW B)) +
          εDDH n (samplePrepareControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile kW sW cW dW B)) +
          εKDF n (samplePrepareControlProfile k₃ s₃ c₃ d₃ B) +
          kdKemSlack F d n := by
        rw [add_assoc _ (F.order (d n) : ℝ≥0)⁻¹]
        exact add_le_add (add_le_add (add_le_add hddh₁ hddh₂) hkdf) le_rfl

/-- Recover asymptotic raw-key Kurosawa–Desmedt IND-CPA security directly from concrete
`WithinDDHControl F` bounds with negligible polynomial-schedule error (`ddh_of_controlWithin`
composed with `DDH.kdRawKEM_indcpa`). -/
theorem kdRawKEM_indcpa_of_controlWithin {F : PrimeOrderGroupFamily}
    {tagNat : F.Desc × List Bool × List Bool → ℕ} {d : ℕ → F.Desc}
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH)
    (hnegDDH : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat) :
    ∀ D : Distinguisher, IsPPT encBool D →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
            (kdEncapsProb F tagNat Prod.snd d) D n))
          (ProbComp.eval (kdRawIdealGame F tagNat Prod.snd d D n)) :=
  DDH.kdRawKEM_indcpa (ddh_of_controlWithin hDDH hnegDDH) htag

/-- Recover asymptotic `Encryption.KEMINDCPA` security of `(kdKeyGenProb F d,
kdEncapsProb F tagNat H d)` directly from concrete `WithinDDHControl F` and `WithinKDFControl F`
bounds with negligible polynomial-schedule error (`ddh_of_controlWithin` and `kdf_of_controlWithin`
composed with `DDH.kemINDCPA_kdEncapsProb`). -/
theorem kemINDCPA_kdEncapsProb_of_controlWithin {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {tagNat : F.Desc × List Bool × List Bool → ℕ} {H : F.Desc × List Bool → List Bool}
    {d : ℕ → F.Desc} {εDDH εKDF : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame fun m => PMF.pure (d m))
      (F.ddhRandomGame fun m => PMF.pure (d m)) (WithinDDHControl F) εDDH)
    (hnegDDH : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun m => PMF.pure (d m)) H)
      (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen) (WithinKDFControl F) εKDF)
    (hnegKDF : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εKDF n b)
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    Encryption.KEMINDCPA keyLen (kdKeyGenProb F d) (kdEncapsProb F tagNat H d) :=
  DDH.kemINDCPA_kdEncapsProb (ddh_of_controlWithin hDDH hnegDDH)
    (kdf_of_controlWithin hKDF hnegKDF) htag hH

/-! ### Concrete sharpness and degenerate-extractor witnesses -/

/-- Exact advantage equality for `constKdfKEMDistinguisher k` against a constant all-`false` key
extractor `H _ = List.replicate k false`: `real` outputs `true` with probability `1` and `ideal`
with probability `1 / 2 ^ k`, giving advantage `1 - 1 / 2 ^ k`. -/
theorem advantage_kemGame_constExtract_eq (F : PrimeOrderGroupFamily) (k : ℕ)
    (tagNat : F.Desc × List Bool × List Bool → ℕ) (d : ℕ → F.Desc) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
        (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
        (constKdfKEMDistinguisher k) n))
      (ProbComp.eval (Encryption.kemIdealGame (fun _ => k) (kdKeyGenProb F d)
        (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
        (constKdfKEMDistinguisher k) n)) =
      1 - (1 : ℝ≥0) / 2 ^ k := by
  have hreal :
      ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
        (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
        (constKdfKEMDistinguisher k) n) = PMF.pure true := by
    simp only [Encryption.kemRealGame, Encryption.kemRealGameWith, constKdfKEMDistinguisher,
      kdEncapsProb, Encryption.encKEMChallenge, encProd_apply, encBits_apply,
      dropDelimited_delimit_append, undelimit_delimit_append, decide_true, pmf_norm,
      PMF.bind_const]
  have hideal :
      ProbComp.eval (Encryption.kemIdealGame (fun _ => k) (kdKeyGenProb F d)
        (kdEncapsProb F tagNat (fun _ => List.replicate k false) d)
        (constKdfKEMDistinguisher k) n) =
        (BitString.uniformList k).map (fun w => decide (w = List.replicate k false)) := by
    simp only [Encryption.kemIdealGame, Encryption.kemIdealGameWith, Encryption.kemRealGameWith,
      constKdfKEMDistinguisher, Encryption.encKEMChallenge, encProd_apply, encBits_apply,
      dropDelimited_delimit_append, undelimit_delimit_append, BitString.eval_sampleList, pmf_norm,
      PMF.bind_const]
    rfl
  rw [hreal, hideal, Game.advantage, show Game.succProbability (PMF.pure true) = 1 by
      simp [Game.succProbability],
    Game.succProbability, Probability.PMF.map_decide_eq_apply_true, BitString.uniformList_apply]
  have hideal_val :
      (if (List.replicate k false).length = k then ((2 : ENNReal) ^ k)⁻¹ else 0).toNNReal =
        (1 : ℝ≥0) / 2 ^ k := by
    simp only [List.length_replicate, ↓reduceIte]
    ennreal_to_nnreal
    rw [one_div]
  have hle : (1 : ℝ≥0) / 2 ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  rw [hideal_val, NNReal.nnDist_eq, tsub_eq_zero_of_le hle, max_eq_left zero_le]

/-- **Degenerate-extractor refutation**: when `kdEncapsProb` uses a constant `k`-bit extractor
`fun _ => List.replicate k false`, there exists a fixed polynomially bounded profile `B` such that
every `WithinDistinguisherControl` error bound `ε` with `ε n B < 1 - 1 / 2 ^ k` fails. -/
theorem not_kemEncapsProb_indistinguishableWithin_of_constExtract
    (F : PrimeOrderGroupFamily) (k : ℕ) (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (d : ℕ → F.Desc) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        ε n B < 1 - (1 : ℝ≥0) / 2 ^ k →
        ¬ Game.IndistinguishableWithin
            (fun D m => ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
              (kdEncapsProb F tagNat (fun _ => List.replicate k false) d) D m))
            (fun D m => ProbComp.eval (Encryption.kemIdealGame (fun _ => k) (kdKeyGenProb F d)
              (kdEncapsProb F tagNat (fun _ => List.replicate k false) d) D m))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_constKdfKEMDistinguisher k)
  exact ⟨B, hB, fun {ε} n hε =>
    Game.IndistinguishableWithin.not_of_lt n B (constKdfKEMDistinguisher k) (hw n)
      (hε.trans_eq (advantage_kemGame_constExtract_eq F k tagNat d n).symm)⟩

/-- Explicit uniform strict-PPT `ChallengeAdversary F` testing whether both `ct.u₁` and `key` equal
the group identity `0` (`u₁ = 0` happens on `r = 0` with probability `(F.order d)⁻¹`). -/
@[expose] def kdZeroCiphertextAdv (F : PrimeOrderGroupFamily) : ChallengeAdversary F :=
  fun _ d ch =>
    pure (decide (F.encode d ch.ct.u₁ = F.encode d 0 ∧ F.encode d ch.key = F.encode d 0))

/-- `kdZeroCiphertextAdv F` is uniform strict PPT. -/
theorem isPPT_kdZeroCiphertextAdv (F : PrimeOrderGroupFamily) :
    (kdZeroCiphertextAdv F).IsPPT := by
  have _ := decCiphertextWords.computableInPolyTime
  let prog : ChallengeInput F → ProbComp Bool := fun x =>
    let u₁Word := (decCiphertextWords.decode (encCiphertextWords x.ct.toWords)).u₁
    let zeroWord := F.smul (x.groupParameters, 0,
      F.encode x.groupParameters (F.generator x.groupParameters))
    pure (decide (u₁Word = zeroWord ∧ F.encode x.groupParameters x.key = zeroWord))
  have hprog : IsPPTOn (encChallengeInput F) encBool prog := by
    realize_ppt [prog]
  exact hprog.congr fun x => by
    have hzero : F.smul (x.groupParameters, 0,
        F.encode x.groupParameters (F.generator x.groupParameters)) =
        F.encode x.groupParameters 0 := by
      simpa only [Nat.cast_zero, zero_smul] using
        F.smul_encode x.groupParameters 0 (F.generator x.groupParameters)
    simp only [kdZeroCiphertextAdv, prog, decCiphertextWords.decode_enc, Ciphertext.toWords, hzero]

/-- **Concrete finite-order sharpness equality** for `kdKEM.cpaExperiment`: testing
`u₁ = 0 ∧ key = 0` via `kdZeroCiphertextAdv F` achieves exact advantage
`(F.order d)⁻¹ - (F.order d)⁻¹ * (F.order d)⁻¹` for every prime-order group `d` (witnessing why
the `(F.order d)⁻¹` loss in `advantage_kdKEM_cpaExperiment_le` is unavoidable). -/
theorem advantage_kdKEM_zeroCiphertext_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d)) :
    Experiment.advantage
      ((kdKEM F d tagFn).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (kdZeroCiphertextAdv F 0 d) false)
      ((kdKEM F d tagFn).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (kdZeroCiphertextAdv F 0 d) true) =
      (F.order d : ℝ≥0)⁻¹ - (F.order d : ℝ≥0)⁻¹ * (F.order d : ℝ≥0)⁻¹ := by
  have hsmul0 (r : ZMod (F.order d)) : r • F.generator d = 0 ↔ r = 0 :=
    ⟨fun hr => (F.smul_generator_bijective d).injective (hr.trans (zero_smul _ _).symm),
      fun hr => hr ▸ zero_smul _ _⟩
  have hpt (pk : PublicKey F d) (r : ZMod (F.order d)) :
      decide (r • F.generator d = 0 ∧ encapsKey tagFn pk r = 0) = decide (r = 0) := by
    by_cases hr : r = 0 <;> simp [hr, hsmul0, encapsKey, zero_smul]
  have hreal :
      ProbComp.eval ((kdKEM F d tagFn).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (kdZeroCiphertextAdv F 0 d) false) =
        (PMF.uniformOfFintype (ZMod (F.order d))).map (fun r => decide (r = 0)) := by
    simp only [KEM.cpaExperiment, kdKEM, kdZeroCiphertextAdv, Bool.false_eq_true, ↓reduceIte,
      encapsCt, (F.encode_injective d).eq_iff, hpt, ProbComp.eval_uniform, pmf_norm,
      PMF.bind_const]
    rfl
  have hideal :
      ProbComp.eval ((kdKEM F d tagFn).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (kdZeroCiphertextAdv F 0 d) true) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
            PMF.pure (decide (r = 0) && decide (ζ = 0)) := by
    simp only [KEM.cpaExperiment, kdKEM, kdZeroCiphertextAdv, ↓reduceIte, encapsCt,
      (F.encode_injective d).eq_iff, hsmul0, Bool.decide_and, ProbComp.eval_uniform, pmf_norm,
      PMF.bind_const]
  rw [Experiment.advantage, Game.advantage, hreal, hideal, Game.succProbability,
    Game.succProbability, Probability.PMF.map_decide_eq_apply_true,
    Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true]
  simp only [PMF.uniformOfFintype_apply, ZMod.card]
  ennreal_to_nnreal
  have hprod_le :
      (F.order d : ℝ≥0)⁻¹ * (F.order d : ℝ≥0)⁻¹ ≤ (F.order d : ℝ≥0)⁻¹ :=
    mul_le_of_le_one_right zero_le
      (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d).one_le))
  rw [NNReal.nnDist_eq, tsub_eq_zero_of_le hprod_le, max_eq_left zero_le]

end Cslib.Crypto.KurosawaDesmedt
