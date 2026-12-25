/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# One native pass of the DVS forking reduction

This module realizes one native pass (`dvsForkPass`) of `FiatShamir.forkingProgram` for a native
DVS word forger (`savedWordReplay`), proves that the pass is uniform strict PPT in its full
input, and establishes exact agreement (`eval_dvsForkPass`) with `OracleComp.forkingAlgorithm`
over `FiatShamir.forkingProgram (F.dvsHashPoint d) (F.dvsWordSigma d m)` by reusing the shared
`SchnorrForkState` machinery in `SchnorrSignature.ForkPass`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.DVSWordTranscript`, `DVSForkBanks`, `DVSForkPassInput`:
  `enc_structure`-encoded transcript, bank, and pass-input structures (reusing
  `SchnorrForkEntry` and `SchnorrForkState` from `SchnorrSignature.ForkPass`).
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsForkPass`: the combined native forking replay pass.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsTranscriptToWord`: projection from typed
  `DVSCommitWord × BitString m × List Bool` transcripts to `DVSWordTranscript`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsForkPass`:
  uniform strict-PPT certificate for one native replay pass.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_dvsForkPass`: exact agreement between `dvsForkPass` and
  `OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.1.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

/-! ### 1. Native pass structures and `enc_structure` encodings -/

/-- Simulated transcript stored in a native DVS pass: commitment words, challenge, and signature. -/
structure DVSWordTranscript where
  /-- Encoded signer-branch commitment `R₁`. -/
  r1Word : List Bool
  /-- Encoded verifier-branch commitment `R₂`. -/
  r2Word : List Bool
  /-- Simulated challenge word. -/
  challengeWord : List Bool
  /-- Encoded DVS signature `encDVSSigWord`. -/
  sigWord : List Bool

/-- Encoding of `DVSWordTranscript` as framed word components. -/
enc_structure encDVSWordTranscript : DVSWordTranscript where
  r1Word : encBits, r2Word : encBits, challengeWord : encBits, sigWord : encBits

/-- Presampled values and fixed public-key words of a native DVS pass. -/
structure DVSForkBanks where
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool
  /-- Simulated transcripts, one consumed per call. -/
  transcripts : List DVSWordTranscript
  /-- Challenge answers, one consumed per own hash query. -/
  answers : List (List Bool)

/-- Encoding of `DVSForkBanks`. -/
enc_structure encDVSForkBanks : DVSForkBanks where
  pkSWord : encBits, pkVWord : encBits, transcripts : (encList encDVSWordTranscript),
  answers : (encList encBits)

/-- Input of one native DVS forking pass. -/
structure DVSForkPassInput where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Encoded `DVSPublicKey` passed to the forger. -/
  publicKey : List Bool
  /-- Saved coin tape. -/
  tape : List Bool
  /-- Fixed key words and presampled transcripts/answers. -/
  banks : DVSForkBanks

/-- Encoding of `DVSForkPassInput`. -/
enc_structure encDVSForkPassInput : DVSForkPassInput where
  secParam : encUnary, publicKey : encBits, tape : encBits, banks : encDVSForkBanks

/-- Project a typed `dvsWordSigma` conversation `(t, c, sigWord)` to `DVSWordTranscript`. -/
@[expose] def dvsTranscriptToWord {m : ℕ} :
    DVSCommitWord × BitString m × List Bool → DVSWordTranscript
  | (t, c, sigWord) => ⟨t.r1Word, t.r2Word, List.ofFn c, sigWord⟩

/-! ### 2. Native step, final check, and strict-PPT pass -/

variable (F : PrimeOrderGroupFamily)

/-- Signing-branch word projection `(reply, point, challenge)` for `wordForkStep`. -/
private def dvsSignFrom (d : F.Desc) (banks : DVSForkBanks) (word : List Bool)
    (tr : DVSWordTranscript) : List Bool × List Bool × List Bool :=
  (tr.sigWord,
    encDVSHashQuery ⟨F.encDesc d, banks.pkSWord, banks.pkVWord, tr.r1Word, tr.r2Word, word⟩,
    tr.challengeWord)

/-- Final check of one native DVS pass via `forkResolve`. -/
private def dvsForkFinish (d : F.Desc) (pkWord : List Bool) (answers : List (List Bool))
    (out : (List Bool × List Bool) × SchnorrForkState) : ℕ × List Bool × List Bool :=
  let ((msg, sigWord), state) := out
  let pk := dvsPKDecoder.decode pkWord
  let sw := dvsSigWordDecoder.decode sigWord
  let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord sw
  let pt := encDVSHashQuery ⟨F.encDesc d, pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩
  forkResolve answers pt sigWord (F.dvsVerifyBits d sigWord) (!state.log.contains msg) state

/-- **One native pass of the DVS forking reduction**. -/
noncomputable def dvsForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : DVSForkPassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  F.dvsForkFinish d input.publicKey input.banks.answers <$>
    wordForkRun machine c e keyC keyD
      (wordForkStep input.banks.answers input.banks.transcripts ⟨[], [], [], []⟩
        (F.dvsSignFrom d input.banks))
      (input.secParam, input.publicKey, input.tape)

/-- **One native DVS forking pass is uniform strict PPT**. -/
theorem isPPTOn_dvsForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encDVSForkPassInput) encSchnorrForkPassOutput
      (fun (d, input) => F.dvsForkPass machine c e keyC keyD d input) := by
  have hsign : ComputableInPolyTime
      (fun x : (F.Desc × DVSForkPassInput) × List Bool × DVSWordTranscript =>
        F.dvsSignFrom x.1.1 x.1.2.banks x.2.1 x.2.2)
      (encProd (encProd F.encDesc encDVSForkPassInput) (encProd encBits encDVSWordTranscript))
      (encProd encBits (encProd encBits encBits)) := by
    have hdesc : ComputableInPolyTime
        (fun x : (F.Desc × DVSForkPassInput) × List Bool × DVSWordTranscript => F.encDesc x.1.1)
        (encProd (encProd F.encDesc encDVSForkPassInput) (encProd encBits encDVSWordTranscript))
        encBits := ((ComputableInPolyTime.fst F.encDesc _).comp (by fun_prop)).encoding_comp
    have := (show ComputableInPolyTime
        (fun x : (F.Desc × DVSForkPassInput) × List Bool × DVSWordTranscript =>
          (⟨F.encDesc x.1.1, x.1.2.banks.pkSWord, x.1.2.banks.pkVWord, x.2.2.r1Word, x.2.2.r2Word,
            x.2.1⟩ : DVSHashQuery))
        (encProd (encProd F.encDesc encDVSForkPassInput) (encProd encBits encDVSWordTranscript))
        encDVSHashQuery by fun_prop).encoding_comp
    realize_ppt [dvsSignFrom]
  have hfin : ComputableInPolyTime
      (fun x : (F.Desc × DVSForkPassInput) × ((List Bool × List Bool) × SchnorrForkState) =>
        F.dvsForkFinish x.1.1 x.1.2.publicKey x.1.2.banks.answers x.2)
      (encProd (encProd F.encDesc encDVSForkPassInput)
        (encProd (encProd encBits encBits) encSchnorrForkState))
      encSchnorrForkPassOutput := by
    have hdesc : ComputableInPolyTime
        (fun x : (F.Desc × DVSForkPassInput) × ((List Bool × List Bool) × SchnorrForkState) =>
          F.encDesc x.1.1)
        (encProd (encProd F.encDesc encDVSForkPassInput)
          (encProd (encProd encBits encBits) encSchnorrForkState))
        encBits := ((ComputableInPolyTime.fst F.encDesc _).comp (by fun_prop)).encoding_comp
    have := (show ComputableInPolyTime
        (fun x : (F.Desc × DVSForkPassInput) ×
            ((List Bool × List Bool) × SchnorrForkState) =>
          let pk := dvsPKDecoder.decode x.1.2.publicKey
          let r := F.dvsCommitWords x.1.1 pk.pkSWord pk.pkVWord (dvsSigWordDecoder.decode x.2.1.2)
          (⟨F.encDesc x.1.1, pk.pkSWord, pk.pkVWord, r.1, r.2, x.2.1.1⟩ : DVSHashQuery))
        (encProd (encProd F.encDesc encDVSForkPassInput)
          (encProd (encProd encBits encBits) encSchnorrForkState))
        encDVSHashQuery by realize_ppt).encoding_comp
    realize_ppt [dvsForkFinish, forkResolve]
  exact (isPPTOn_wordForkPass encDVSWordTranscript machine c e keyC keyD
    (fun x : F.Desc × DVSForkPassInput => (x.2.secParam, x.2.publicKey, x.2.tape))
    (fun x => x.2.banks.answers) (fun x => x.2.banks.transcripts) ⟨[], [], [], []⟩
    (fun x => F.dvsSignFrom x.1 x.2.banks)
    (fun x => F.dvsForkFinish x.1 x.2.publicKey x.2.banks.answers)
    (by fun_prop) (by fun_prop) (by fun_prop) hsign hfin).congr fun _ => rfl

/-! ### 3. Agreement with `FiatShamir.forkingProgram` -/

/-- **One native DVS pass agrees with `OracleComp.forkingAlgorithm` over
`FiatShamir.forkingProgram`**. -/
theorem eval_dvsForkPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (y : F.Carrier d × F.Carrier d) (coins : List Bool)
    (trs : List (DVSCommitWord × BitString m × List Bool))
    (htrsPk : ∀ t c sig, (t, c, sig) ∈ trs →
      t.pkSWord = F.encode d y.1 ∧ t.pkVWord = F.encode d y.2)
    (htrsLen : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    let pkS := F.encode d y.1
    let pkV := F.encode d y.2
    let pkWord := encDVSPublicKey ⟨F.encDesc d, pkS, pkV⟩
    ProbComp.eval (F.dvsForkPass machine c e keyC keyD d
        ⟨n, pkWord, coins, ⟨pkS, pkV, trs.map dvsTranscriptToWord,
          (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (FiatShamir.forkingProgram (F.dvsHashPoint d) (F.dvsWordSigma d m)
          (F.dvsDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n)))
        (y, coins, trs) answers)) := by
  dsimp only
  let pkS := F.encode d y.1
  let pkV := F.encode d y.2
  let pkWord := encDVSPublicKey ⟨F.encDesc d, pkS, pkV⟩
  let decodeSig : List Bool → DVSCommitWord × List Bool := fun sigWord =>
    let r := F.dvsCommitWords d pkS pkV (dvsSigWordDecoder.decode sigWord)
    (⟨pkS, pkV, r.1, r.2⟩, sigWord)
  simpa only [dvsForkPass, OracleComp.forkingAlgorithm, FiatShamir.forkingProgram] using
    eval_wordForkPass machine c e keyC keyD n pkWord coins
      (FiatShamir.signer (Z := List Bool) (F.dvsHashPoint d))
      (FiatShamir.check (F.dvsHashPoint d) (F.dvsWordSigma d m) y)
      Prod.snd decodeSig dvsTranscriptToWord ⟨[], [], [], []⟩
      (F.dvsSignFrom d ⟨pkS, pkV, trs.map dvsTranscriptToWord, (List.ofFn answers).map List.ofFn⟩)
      (fun _ sig => F.dvsVerifyBits d sig) (fun msg _ st => !st.log.contains msg)
      (F.dvsForkFinish d pkWord ((List.ofFn answers).map List.ofFn))
      trs htrsLen answers default
      (fun ⟨t, ch, sig⟩ htr word =>
        let ⟨hpkS, hpkV⟩ := htrsPk t ch sig htr
        ⟨(t, sig), F.dvsHashPoint d (word, t), ch, rfl, by
          simp [dvsSignFrom, dvsTranscriptToWord, dvsHashPoint, pkS, pkV, hpkS, hpkV]⟩)
      ((F.dvsDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n)).forge y
        coins)
      (run_interpret_wordTypedRawStep_savedWordReplay
        (ForkingReduction.handler (FiatShamir.signer (Z := List Bool) (F.dvsHashPoint d)))
        Prod.snd decodeSig machine c e keyC keyD n pkWord coins ⟨[], [], 0, trs⟩)
      (fun msg sig st used => by
        simp only [dvsForkFinish, pkWord, dvsPKDecoder.decode_enc, forkResolve, forkResolveWith,
          forkLookupChallenge, decodeSig, FiatShamir.check, dvsHashPoint]
        rfl)
      (fun msg sig ch => by
        simp only [FiatShamir.check, dvsWordSigma, decodeSig, pkS, pkV, beq_self_eq_true,
          Bool.true_and])
      (fun msg _ _ _ => Bool.eq_iff_iff.mpr (by simp [FiatShamir.check, forkNativeState]))

end Cslib.Crypto.PrimeOrderGroupFamily
