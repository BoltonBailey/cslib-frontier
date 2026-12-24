/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BlindSchnorr
public import CslibFrontier.Crypto.Protocols.FROST
public import CslibFrontier.Crypto.Protocols.MuSig
public import CslibFrontier.Crypto.Protocols.Signatures.Unified.Core
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Blind, Multi-, and Threshold Signature Protocols

Canonical library wiring, checked negative attack witnesses, interactive two-phase oracle boundary
witnesses, and concrete finite-field non-vacuity checks for the unified blind, multi-, and
threshold signature interfaces defined in `CslibFrontier.Crypto.Protocols.Signatures.Unified.Core`
(downstream computational ROM/AGM reductions tracked in `#18079`).

## Main definitions

* **Canonical library wiring:** `blindSchnorrBlindSignature`
  (`CslibFrontier.Crypto.Protocols.BlindSchnorr`), `musig2MultiSignature`
  (`CslibFrontier.Crypto.Protocols.MuSig`), and `frostThresholdSignature` / `frostBadShares` /
  `frostThresholdSignatureOfSuite` (`CslibFrontier.Crypto.Protocols.FROST`, `Shamir.Params`,
  `RFC9591HashSuite`).
* **Negative attack targets & adversaries:** `naiveMultiSig`, `naiveRogueKeyAdversary`, and
  `frostThresholdViolationAdversary`.

## Main results

* **Blind Schnorr:** `blindSchnorrBlindSignature_correct`,
  `blindSchnorrBlindSignature_prob_correct`, `blindSchnorrBlindSignature_toSignatureScheme_correct`,
  `blindSchnorrBlindSignature_blindness_eval_eq`,
  `blindSchnorrBlindSignature_blindness_advantage_zero`, and `blindSchnorrBlindSignature_blindness`.
* **MuSig2:** `musig2MultiSignature_correct`, `musig2MultiSignature_honest_prob_one`, and
  single-fault equivalence `musig2MultiSignature_verify_aggregate_iff_verifyPartial`.
* **FROST:** `mem_frostBadShares_iff`,
  `frostThresholdSignature_aggregate_eq_insufficientQuorum_iff`,
  `frostThresholdSignature_correct`, `frostThresholdSignature_honest_prob_one`,
  `frostThresholdSignature_identifiableAbort`, and `frostThresholdSignature_singleFault_blame`.
* **Checked negative attack & boundary witnesses:** rogue-key cancellation
  (`naiveMultiSig_rogueKey_attack_advantage_one`, exact `= 1`), FROST threshold-violation boundary
  (`frost_thresholdViolation_forgery_advantage_one` `= 1` vs.
  `frost_thresholdViolation_rejected_under_strict_guard` `= 0`), FROST minimum-quorum aggregation
  boundary (sub-threshold `∅` and honest singleton `{0}` rejected with `.insufficientQuorum` vs.
  authorized `{0, 1}` aggregating to a valid signature over `ZMod 11`), interactive two-phase
  oracle session/freshness boundary witnesses over `ZMod 7` and `ZMod 11`, and RFC 9591 `H1`–`H5`
  concrete checks.

## Scope

`frostThresholdSignature` wires `CslibFrontier.Crypto.Protocols.FROST` directly (and
`frostThresholdSignatureOfSuite` instantiates its hash oracles from `RFC9591HashSuite`);
word-level `CslibFrontier.Crypto.Computational.FROST.Scheme` shares that same `FROST` algebraic
core without importing Turing-machine dependencies into this protocol-interface module. Standalone
FROST nonce-reuse / effective-nonce-collision share recovery is already formalized in
`CslibFrontier.Crypto.Protocols.FROST.Concrete`
(`FROST.not_frostShareUnrecoverable_of_effectiveNonce_eq`) and is not duplicated here.
Computational ROM / AGM forking reductions (OMDL, ROS, interactive EUF-CMA) are out of scope for
this module and tracked in `#18079`.

## References

* D. Connolly, C. Komlo, I. Goldberg, and C. A. Wood, *The Flexible Round-Optimized Schnorr
  Threshold (FROST) Protocol for Two-Round Schnorr Signatures*, IRTF RFC 9591, June 2024,
  Sections 4.1-4.6, Section 5 (Sections 5.1-5.4: `commit`, `sign`, `aggregate`,
  `verify_signature_share`, Identifiable Abort), and Section 6.2 (`FROST(ristretto255, SHA-512)`
  fixed-prefix `H1`-`H5` concatenation; Sections 6.1 and 6.3-6.5 use ciphersuite-specific
  `H1`-`H3`; <https://www.rfc-editor.org/rfc/rfc9591.html>).
* C. Komlo, I. Goldberg, *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020
  (locator not verified).
* J. Nick, T. Ruffing, Y. Seurin, *MuSig2: Simple Two-Round Schnorr Multi-Signatures*, CRYPTO 2021,
  Section 2.2 (locator not verified).
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapters 13 and 22.
-/

public section

namespace Cslib.Crypto.Protocols.Signatures

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing

/-! ### 6. Canonical Wiring: Blind Schnorr as `BlindSignature` -/

section BlindSchnorrWiring

variable {q : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Canonical `BlindSignature` instance wiring `Cslib.Crypto.Protocols.BlindSchnorr` directly. -/
@[expose] noncomputable def blindSchnorrBlindSignature [NeZero q] (g : G) (H : G → M → ZMod q) :
    BlindSignature G (ZMod q) M G (ZMod q) (ZMod q) (ZMod q) (BlindSchnorr.BlindFactor q)
      (BlindSchnorr.Sig G q) where
  keyGen := do let sk ← $ᵗ ZMod q; return ⟨sk • g, sk⟩
  signerCommit _sk := do let k ← $ᵗ ZMod q; return ⟨k, k • g⟩
  userBlind pk m R := do
    let bf ← $ᵗ BlindSchnorr.BlindFactor q
    return ⟨bf, BlindSchnorr.blindChallenge H g pk R m bf⟩
  signerRespond sk k c' := pure (BlindSchnorr.honestResp k sk c')
  userUnblind pk _m R bf c' s' :=
    if BlindSchnorr.verifyBlind g pk R c' s' then some (BlindSchnorr.unblindSig g pk R s' bf)
    else none
  verify pk m sig := decide (BlindSchnorr.verify g H pk m sig)

/-- Verification in `blindSchnorrBlindSignature` reduces to deciding `BlindSchnorr.verify`. -/
@[simp, scoped grind =]
theorem blindSchnorrBlindSignature_verify [NeZero q] (g : G) (H : G → M → ZMod q)
    (pk : G) (m : M) (sig : BlindSchnorr.Sig G q) :
    (blindSchnorrBlindSignature g H).verify pk m sig =
      decide (BlindSchnorr.verify g H pk m sig) := rfl

/-- Correctness of the wired Blind Schnorr `BlindSignature` instance. -/
theorem blindSchnorrBlindSignature_correct [NeZero q] (g : G) (H : G → M → ZMod q) :
    (blindSchnorrBlindSignature g H).Correct := by
  intro kp hkp m res hres
  dsimp only [blindSchnorrBlindSignature] at hkp
  supp_cases hkp with ⟨sk, rfl⟩
  dsimp only [BlindSignature.honestSign, blindSchnorrBlindSignature] at hres
  supp_cases hres with ⟨cm, ⟨k, rfl⟩, bl, ⟨bf, rfl⟩, rfl⟩
  have hvb := BlindSchnorr.verifyBlind_honest g sk k
    (BlindSchnorr.blindChallenge H g (sk • g) (k • g) m bf)
  have hv := BlindSchnorr.verify_honest g H sk k m bf
  refine ⟨BlindSchnorr.unblindSig g (sk • g) (k • g)
      (BlindSchnorr.honestResp k sk (BlindSchnorr.blindChallenge H g (sk • g) (k • g) m bf)) bf,
    by simp only [hvb, ↓reduceIte], ?_⟩
  simp only [blindSchnorrBlindSignature_verify, decide_eq_true_eq]
  exact hv

/-- Honest Blind Schnorr execution accepts with exact real probability `1`. -/
theorem blindSchnorrBlindSignature_prob_correct [NeZero q] (g : G) (H : G → M → ZMod q) (m : M) :
    Pr[(blindSchnorrBlindSignature g H).correctnessExperiment m] = 1 :=
  BlindSignature.prob_correctnessExperiment_of_correct (blindSchnorrBlindSignature_correct g H) m

/-- Correctness of the induced `Cslib.Crypto.Signature.Scheme` view of Blind Schnorr. -/
theorem blindSchnorrBlindSignature_toSignatureScheme_correct [NeZero q] (g : G)
    (H : G → M → ZMod q) :
    ((blindSchnorrBlindSignature g H).toSignatureScheme (· • g)).Correct :=
  BlindSignature.toSignatureScheme_correct (blindSchnorrBlindSignature_correct g H) fun kp hkp => by
    dsimp only [blindSchnorrBlindSignature] at hkp
    supp_cases hkp with ⟨sk, rfl⟩
    rfl

private def blindSchnorrViewToTranscript {St₂ : Type} (pk : G)
    (v : BlindSchnorr.BlindnessView St₂ G q) :
    BlindSignature.BlindnessTranscript G G (ZMod q) (ZMod q) (BlindSchnorr.Sig G q) St₂ :=
  ⟨pk, v.R₀, v.R₁, v.c'₀, v.c'₁, v.st, v.s'₀, v.s'₁, v.out.map fun sp => ⟨sp.sig₀, sp.sig₁⟩⟩

private theorem releaseBlindPair_blindSchnorr (g pk R₀ R₁ : G) (c'₀ c'₁ s'₀ s'₁ : ZMod q)
    (bf₀ bf₁ : BlindSchnorr.BlindFactor q) (b : Bool) :
    BlindSignature.releaseBlindPair
        (if BlindSchnorr.verifyBlind g pk R₀ c'₀ s'₀ then
          some (BlindSchnorr.unblindSig g pk R₀ s'₀ bf₀) else none)
        (if BlindSchnorr.verifyBlind g pk R₁ c'₁ s'₁ then
          some (BlindSchnorr.unblindSig g pk R₁ s'₁ bf₁) else none) b =
      (BlindSchnorr.assembleOutput g pk R₀ R₁ c'₀ c'₁ s'₀ s'₁ bf₀ bf₁ b).map
        (fun sp => ⟨sp.sig₀, sp.sig₁⟩) := by
  simp only [BlindSchnorr.assembleOutput]
  by_cases h0 : BlindSchnorr.verifyBlind g pk R₀ c'₀ s'₀ <;>
    by_cases h1 : BlindSchnorr.verifyBlind g pk R₁ c'₁ s'₁
  · cases b <;> simp only [h0, h1, and_self, ↓reduceIte, BlindSignature.releaseBlindPair,
      Option.map_some, Bool.false_eq_true]
  · simp only [h0, h1, and_false, ↓reduceIte, BlindSignature.releaseBlindPair_none_right,
      Option.map_none]
  · simp only [h0, h1, false_and, ↓reduceIte, BlindSignature.releaseBlindPair_none_left,
      Option.map_none]
  · simp only [h0, h1, and_false, ↓reduceIte, BlindSignature.releaseBlindPair_none_left,
      Option.map_none]

/-- **Unconditional Blind Schnorr blindness (exact `PMF` identity)**: delegates directly to
`BlindSchnorr.blindnessView_eq`. -/
theorem blindSchnorrBlindSignature_blindness_eval_eq [Fact q.Prime] [Fintype G]
    {St₁ St₂ : Type} (g : G) (hg : g ≠ 0) (hcard : Fintype.card G = q) (H : G → M → ZMod q)
    (A : BlindSignature.BlindnessAdversary G M G (ZMod q) (ZMod q) (BlindSchnorr.Sig G q) St₁ St₂) :
    ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A false) =
      ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A true) := by
  simp only [BlindSignature.blindnessExperiment, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ch _ => ?_
  let signer : BlindSchnorr.BlindSigner St₁ St₂ G q :=
    { commit := PMF.pure ⟨ch.state, ch.commit₀, ch.commit₁⟩
      respond := fun st c₀ c₁ =>
        (ProbComp.eval (A.respond st c₀ c₁)).map fun rp => ⟨rp.state, rp.resp₀, rp.resp₁⟩ }
  have hview (b : Bool) :
      ((ProbComp.eval ((blindSchnorrBlindSignature g H).userBlind ch.pk
          (if b then ch.msg₁ else ch.msg₀) ch.commit₀)).bind fun bl₀ =>
        (ProbComp.eval ((blindSchnorrBlindSignature g H).userBlind ch.pk
          (if b then ch.msg₀ else ch.msg₁) ch.commit₁)).bind fun bl₁ =>
          (ProbComp.eval (A.respond ch.state bl₀.challenge bl₁.challenge)).bind fun rp =>
            ProbComp.eval (A.distinguish ⟨ch.pk, ch.commit₀, ch.commit₁, bl₀.challenge,
              bl₁.challenge, rp.state, rp.resp₀, rp.resp₁,
              BlindSignature.releaseBlindPair
                ((blindSchnorrBlindSignature g H).userUnblind ch.pk
                  (if b then ch.msg₁ else ch.msg₀) ch.commit₀ bl₀.state bl₀.challenge rp.resp₀)
                ((blindSchnorrBlindSignature g H).userUnblind ch.pk
                  (if b then ch.msg₀ else ch.msg₁) ch.commit₁ bl₁.state bl₁.challenge rp.resp₁)
                b⟩)) =
      (BlindSchnorr.blindnessView g H ch.pk ch.msg₀ ch.msg₁ signer b).bind fun v =>
        ProbComp.eval (A.distinguish (blindSchnorrViewToTranscript ch.pk v)) := by
    simp only [blindSchnorrBlindSignature, BlindSchnorr.blindnessView, signer, pmf_norm,
      ProbComp.eval_uniform, releaseBlindPair_blindSchnorr, blindSchnorrViewToTranscript]
  exact (hview false).trans
    ((congrArg (fun μ => μ.bind fun v =>
        ProbComp.eval (A.distinguish (blindSchnorrViewToTranscript ch.pk v)))
      (BlindSchnorr.blindnessView_eq g hg hcard H ch.pk ch.msg₀ ch.msg₁ signer)).trans
      (hview true).symm)

/-- **Unconditional Blind Schnorr blindness (exact advantage `= 0`)**. -/
theorem blindSchnorrBlindSignature_blindness_advantage_zero [Fact q.Prime] [Fintype G]
    {St₁ St₂ : Type} (g : G) (hg : g ≠ 0) (hcard : Fintype.card G = q) (H : G → M → ZMod q)
    (A : BlindSignature.BlindnessAdversary G M G (ZMod q) (ZMod q) (BlindSchnorr.Sig G q) St₁ St₂) :
    Game.advantage
      (ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A false))
      (ProbComp.eval ((blindSchnorrBlindSignature g H).blindnessExperiment A true)) = 0 := by
  rw [blindSchnorrBlindSignature_blindness_eval_eq g hg hcard H A]
  exact Game.advantage_self _

/-- **Asymptotic Blind Schnorr blindness** against every adversary class `Admissible`. -/
theorem blindSchnorrBlindSignature_blindness
    {q : ℕ → ℕ} {G M : ℕ → Type}
    [∀ κ, Fact (q κ).Prime] [∀ κ, AddCommGroup (G κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]
    [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (g : ∀ κ, G κ) (hg : ∀ κ, g κ ≠ 0) (hcard : ∀ κ, Fintype.card (G κ) = q κ)
    (H : ∀ κ, G κ → M κ → ZMod (q κ))
    (Admissible : ∀ {St₁ St₂ : ℕ → Type},
      ((κ : ℕ) → BlindSignature.BlindnessAdversary (G κ) (M κ) (G κ) (ZMod (q κ)) (ZMod (q κ))
        (BlindSchnorr.Sig (G κ) (q κ)) (St₁ κ) (St₂ κ)) → Prop) :
    BlindSignature.Blindness (fun κ => blindSchnorrBlindSignature (g κ) (H κ)) Admissible := by
  intro St₁ St₂
  have heq :
      (fun (A : (κ : ℕ) → BlindSignature.BlindnessAdversary (G κ) (M κ) (G κ) (ZMod (q κ))
          (ZMod (q κ)) (BlindSchnorr.Sig (G κ) (q κ)) (St₁ κ) (St₂ κ)) κ =>
        ProbComp.eval ((blindSchnorrBlindSignature (g κ) (H κ)).blindnessExperiment (A κ) false)) =
      (fun (A : (κ : ℕ) → BlindSignature.BlindnessAdversary (G κ) (M κ) (G κ) (ZMod (q κ))
          (ZMod (q κ)) (BlindSchnorr.Sig (G κ) (q κ)) (St₁ κ) (St₂ κ)) κ =>
        ProbComp.eval ((blindSchnorrBlindSignature (g κ) (H κ)).blindnessExperiment (A κ) true)) :=
    funext fun A => funext fun κ =>
      blindSchnorrBlindSignature_blindness_eval_eq (g κ) (hg κ) (hcard κ) (H κ) (A κ)
  rw [heq]
  exact Game.Indistinguishable.refl _ _

end BlindSchnorrWiring

/-! ### 7. Canonical Wiring: MuSig2 as `MultiSignature` & Rogue-Key Cancellation Attack -/

section MuSigWiring

variable {q n ν : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Canonical `MultiSignature` instance wiring `Cslib.Crypto.Protocols.MuSig` (MuSig2) directly. -/
@[expose] noncomputable def musig2MultiSignature [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    MultiSignature n G (ZMod q) M (Fin ν → ZMod q) (Fin ν → G) (ZMod q)
      (AdaptorSig.SchnorrSig G q) where
  keyGen := do let sk ← $ᵗ ZMod q; return ⟨sk • g, sk⟩
  keyAgg := MuSig.aggPk H_agg
  nonceGen := do let r ← $ᵗ (Fin ν → ZMod q); return ⟨r, fun j => r j • g⟩
  partialSign := MuSig.musig2PartialSig H_agg H_non H_sig
  verifyPartial pks R_pub m i s_i :=
    decide (MuSig.musig2VerifyPartial g H_agg H_non H_sig pks R_pub m i s_i)
  aggregate := MuSig.musig2Aggregate H_agg H_non
  verify pk_agg m sig := decide (AdaptorSig.verify g H_sig pk_agg m sig)

/-- Support-level correctness of the wired MuSig2 `MultiSignature` instance. -/
theorem musig2MultiSignature_correct [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (musig2MultiSignature g H_agg H_non H_sig).Correct := by
  intro kps hkps nonces hnonces m
  have hsk : ∀ i : Fin n, (kps i).pk = (kps i).sk • g := fun i => by
    have hi := hkps i
    dsimp only [musig2MultiSignature] at hi
    supp_cases hi with ⟨sk, hEq⟩
    rw [hEq]
  have hR : ∀ i j, (nonces i).pub j = (nonces i).sec j • g := fun i j => by
    have hi := hnonces i
    dsimp only [musig2MultiSignature] at hi
    supp_cases hi with ⟨r, hEq⟩
    rw [hEq]
  simp only [musig2MultiSignature, decide_eq_true_eq]
  exact MuSig.verify_musig2Aggregate_honest g H_agg H_non H_sig
    (fun i => (kps i).pk) (fun i => (kps i).sk) (fun i => (nonces i).pub)
    (fun i => (nonces i).sec) m hsk hR

/-- Honest `n`-party MuSig2 execution verifies with exact real probability `1`. -/
theorem musig2MultiSignature_honest_prob_one [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (m : M) :
    Pr[(musig2MultiSignature g H_agg H_non H_sig).honestExperiment m] = 1 :=
  MultiSignature.prob_honestExperiment_of_correct
    (musig2MultiSignature_correct g H_agg H_non H_sig) m

/-- **MuSig2 single-fault verification equivalence**: when every cosigner `i ≠ j` passes
`verifyPartial`, the unguarded aggregated signature passes `verify` iff cosigner `j` passes
`verifyPartial`. -/
theorem musig2MultiSignature_verify_aggregate_iff_verifyPartial [NeZero q] (g : G)
    (H_agg : (Fin n → G) → G → ZMod q) (H_non : G → (Fin ν → G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pks : Fin n → G) (R_pub : Fin n → Fin ν → G) (m : M)
    (s : Fin n → ZMod q) (j : Fin n)
    (hothers : ∀ i : Fin n, i ≠ j →
      (musig2MultiSignature g H_agg H_non H_sig).verifyPartial pks R_pub m i (s i) = true) :
    (musig2MultiSignature g H_agg H_non H_sig).verify (MuSig.aggPk H_agg pks) m
        ((musig2MultiSignature g H_agg H_non H_sig).aggregate pks R_pub m s) = true ↔
      (musig2MultiSignature g H_agg H_non H_sig).verifyPartial pks R_pub m j (s j) = true := by
  simp only [musig2MultiSignature, decide_eq_true_eq] at hothers ⊢
  set R_agg := MuSig.musig2AggNonce R_pub
  set b := MuSig.musig2Binding H_agg H_non pks R_agg m
  set c := MuSig.musig2Challenge H_agg H_non H_sig pks R_agg m
  set restR := ∑ i ∈ Finset.univ.erase j, MuSig.musig2EffAggNonce (R_pub i) b
  set restK := ∑ i ∈ Finset.univ.erase j, c • (MuSig.keyAggCoeff H_agg pks i • pks i)
  have hRsum : MuSig.musig2RoundNonce H_agg H_non pks R_agg m =
      MuSig.musig2EffAggNonce (R_pub j) b + restR := by
    have hsplit : MuSig.musig2RoundNonce H_agg H_non pks R_agg m =
        ∑ i : Fin n, MuSig.musig2EffAggNonce (R_pub i) b := by
      simp only [MuSig.musig2RoundNonce, MuSig.musig2EffAggNonce, R_agg, MuSig.musig2AggNonce]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.smul_sum
    rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : ∑ i ∈ Finset.univ.erase j, s i • g = restR + restK := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hothers i (Finset.mem_erase.mp hi).1
  rw [AdaptorSig.verify, MuSig.musig2Aggregate]
  dsimp only
  rw [Finset.sum_smul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), herase,
    show H_sig (MuSig.aggPk H_agg pks)
        (MuSig.musig2RoundNonce H_agg H_non pks R_agg m) m = c from rfl,
    hRsum, MuSig.aggPk, Finset.smul_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  change s j • g + (restR + restK) =
      (MuSig.musig2EffAggNonce (R_pub j) b + restR) +
        (c • (MuSig.keyAggCoeff H_agg pks j • pks j) + restK) ↔
    s j • g = MuSig.musig2EffAggNonce (R_pub j) b + c • (MuSig.keyAggCoeff H_agg pks j • pks j)
  rw [show (MuSig.musig2EffAggNonce (R_pub j) b + restR) +
        (c • (MuSig.keyAggCoeff H_agg pks j • pks j) + restK) =
      (MuSig.musig2EffAggNonce (R_pub j) b + c • (MuSig.keyAggCoeff H_agg pks j • pks j)) +
        (restR + restK) by abel]
  exact add_right_cancel_iff

/-! #### Naive Additive Multi-Signature & Rogue-Key Cancellation Attack (Advantage = 1) -/

/-- Vulnerable naive additive multi-signature scheme aggregating public keys as `∑ i, pks i`
(`MuSig.naiveAggPk`) without key-aggregation coefficients. -/
@[expose] noncomputable def naiveMultiSig [NeZero q] (g : G) (H_sig : G → G → M → ZMod q) :
    MultiSignature n G (ZMod q) M (ZMod q) G (ZMod q) (AdaptorSig.SchnorrSig G q) where
  keyGen := do let sk ← $ᵗ ZMod q; return ⟨sk • g, sk⟩
  keyAgg := MuSig.naiveAggPk
  nonceGen := do let r ← $ᵗ ZMod q; return ⟨r, r • g⟩
  partialSign pks R_pub m _i r_i sk_i :=
    r_i + H_sig (MuSig.naiveAggPk pks) (∑ j : Fin n, R_pub j) m * sk_i
  verifyPartial pks R_pub m i s_i :=
    decide (s_i • g = R_pub i + H_sig (MuSig.naiveAggPk pks) (∑ j : Fin n, R_pub j) m • pks i)
  aggregate _pks R_pub _m s := MuSig.musig1Aggregate (∑ j : Fin n, R_pub j) s
  verify pk_agg m sig := decide (AdaptorSig.verify g H_sig pk_agg m sig)

/-- Explicit zero-query rogue-key cancellation adversary against `naiveMultiSig`. -/
@[expose] def naiveRogueKeyAdversary (g : G) (H_sig : G → G → M → ZMod q)
    (honestIdx rogIdx : Fin n) (x_rogue r_rogue : ZMod q) (targetMsg : M) :
    MultiSignature.RogueKeyAdversary n G M G (ZMod q) (AdaptorSig.SchnorrSig G q) :=
  fun pkStar =>
    pure ⟨MuSig.naiveRoguePks g (fun _ => pkStar) rogIdx x_rogue, honestIdx, targetMsg,
      AdaptorSig.schnorrSign g H_sig x_rogue targetMsg r_rogue⟩

/-- **Checked negative witness (exact advantage = 1)**: against plain additive key aggregation
`naiveMultiSig`, `naiveRogueKeyAdversary` achieves rogue-key `EUF-CMA` advantage `= 1` with zero
signing-oracle queries. -/
theorem naiveMultiSig_rogueKey_attack_advantage_one [NeZero q] [DecidableEq M]
    (g : G) (H_sig : G → G → M → ZMod q) {honestIdx rogIdx : Fin n} (hne : honestIdx ≠ rogIdx)
    (x_rogue r_rogue : ZMod q) (targetMsg : M) :
    Game.advantage
      (ProbComp.eval ((naiveMultiSig g H_sig).rogueKeyEufCmaExperiment
        (naiveRogueKeyAdversary g H_sig honestIdx rogIdx x_rogue r_rogue targetMsg)))
      (PMF.pure false) = 1 := by
  have heval :
      ProbComp.eval ((naiveMultiSig g H_sig).rogueKeyEufCmaExperiment
        (naiveRogueKeyAdversary g H_sig honestIdx rogIdx x_rogue r_rogue targetMsg)) =
      PMF.pure true := by
    simp only [MultiSignature.rogueKeyEufCmaExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp _ => ?_
    have hkey : MuSig.naiveRoguePks g (fun _ => kp.pk) rogIdx x_rogue honestIdx = kp.pk :=
      Function.update_of_ne hne _ _
    have hforge := (MuSig.naiveRogueKey_forge g H_sig (fun _ => kp.pk) rogIdx x_rogue r_rogue
      targetMsg).2
    simp only [naiveRogueKeyAdversary, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_bind, MultiSignature.RogueKeyOracleState.empty,
      List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_true, naiveMultiSig, hkey, hforge]
  rw [heval, Game.advantage_pure_of_ne (by decide)]

end MuSigWiring

/-! ### 8. Canonical Wiring: FROST as `ThresholdSignature` & Boundary Witnesses -/

section FROSTWiring

variable {q : ℕ} [Fact q.Prime] {G M Party : Type}
  [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
  [Fintype Party] [DecidableEq Party]

/-- Subset of `quorum` whose partial signatures fail `FROST.verifyShare`. -/
@[expose] noncomputable def frostBadShares (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pk : G) (quorum : Finset Party)
    (commits : Party → FROST.CommitPair G) (vks : Party → G) (m : M)
    (shares : Party → ZMod q) : Finset Party :=
  let ρ := fun j => H_bind pk j quorum commits m
  let c := H_sig (FROST.groupCommit quorum commits ρ) pk m
  quorum.filter fun i =>
    !decide (FROST.verifyShare g (commits i) (ρ i) (FROST.shamirWeight params quorum i) c
      (vks i) (shares i))

/-- A party lies in `frostBadShares` iff it belongs to `quorum` and its partial signature fails
`FROST.verifyShare`. -/
@[simp, scoped grind =]
theorem mem_frostBadShares_iff (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pk : G) (quorum : Finset Party)
    (commits : Party → FROST.CommitPair G) (vks : Party → G) (m : M)
    (shares : Party → ZMod q) (i : Party) :
    i ∈ frostBadShares g params H_bind H_sig pk quorum commits vks m shares ↔
      i ∈ quorum ∧
        ¬ FROST.verifyShare g (commits i) (H_bind pk i quorum commits m)
          (FROST.shamirWeight params quorum i)
          (H_sig (FROST.groupCommit quorum commits (fun j => H_bind pk j quorum commits m)) pk m)
          (vks i) (shares i) := by
  simp only [frostBadShares, Finset.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]

/-- Canonical `ThresholdSignature` instance wiring `Cslib.Crypto.Protocols.FROST` and
`Shamir.Params` directly with minimum-quorum enforcement (`params.threshold + 1 ≤ quorum.card`;
IRTF RFC 9591, Sections 5 and 5.3) and identifiable-abort aggregation via `FROST.verifyShare`. -/
@[expose] noncomputable def frostThresholdSignature (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    ThresholdSignature Party G (ZMod q) M (FROST.NoncePair q) (FROST.CommitPair G) (ZMod q)
      (FROST.Sig G q) where
  threshold := params.threshold + 1
  keyGen := do
    let sk ← $ᵗ ZMod q
    let r ← $ᵗ Shamir.Randomness params
    return ⟨sk • g,
      fun i => Shamir.share params r sk i • g,
      fun i => Shamir.share params r sk i⟩
  commitGen := do let np ← $ᵗ FROST.NoncePair q; return ⟨np, FROST.commitNonces g np⟩
  partialSign pk quorum commits m i np sk_i :=
    let ρ := fun j => H_bind pk j quorum commits m
    let c := H_sig (FROST.groupCommit quorum commits ρ) pk m
    FROST.partialSign np (ρ i) (FROST.shamirWeight params quorum i) sk_i c
  verifyShare pk quorum commits m i vk_i z_i :=
    let ρ := fun j => H_bind pk j quorum commits m
    let c := H_sig (FROST.groupCommit quorum commits ρ) pk m
    decide (FROST.verifyShare g (commits i) (ρ i) (FROST.shamirWeight params quorum i) c vk_i z_i)
  aggregate pk quorum commits vks m shares :=
    if params.threshold + 1 ≤ quorum.card then
      let ρ := fun j => H_bind pk j quorum commits m
      let R := FROST.groupCommit quorum commits ρ
      let bad := frostBadShares g params H_bind H_sig pk quorum commits vks m shares
      if bad.Nonempty then .blame bad else .signature (FROST.aggregate quorum R shares)
    else
      .insufficientQuorum
  verify pk m sig := decide (FROST.verify g H_sig pk m sig)

/-- Wire an `RFC9591HashSuite` and byte serializers directly into `frostThresholdSignature`,
deriving `H_bind` from `S.frostBindingFactor` (`H1`, `H4`, `H5`) and `H_sig` from
`S.frostChallenge` (`H2`). -/
noncomputable abbrev frostThresholdSignatureOfSuite (g : G) (params : Shamir.Params (ZMod q) Party)
    (S : RFC9591HashSuite q) (encodePoint : G → List Byte)
    (encodeCommitList : Finset Party → (Party → FROST.CommitPair G) → List Byte)
    (encodeMsg : M → List Byte) (encodeParty : Party → List Byte) :
    ThresholdSignature Party G (ZMod q) M (FROST.NoncePair q) (FROST.CommitPair G) (ZMod q)
      (FROST.Sig G q) :=
  frostThresholdSignature g params
    (fun pk i quorum commits m =>
      S.frostBindingFactor (encodePoint pk) (encodeCommitList quorum commits)
        (encodeMsg m) (encodeParty i))
    (fun R pk m => S.frostChallenge (encodePoint R) (encodePoint pk) (encodeMsg m))

/-- Minimum quorum size of `frostThresholdSignature` is `params.threshold + 1`. -/
@[simp, scoped grind =]
theorem frostThresholdSignature_threshold (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).threshold = params.threshold + 1 := rfl

/-- Verification in `frostThresholdSignature` reduces to deciding `FROST.verify`. -/
@[simp, scoped grind =]
theorem frostThresholdSignature_verify (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pk : G) (m : M) (sig : FROST.Sig G q) :
    (frostThresholdSignature g params H_bind H_sig).verify pk m sig =
      decide (FROST.verify g H_sig pk m sig) := rfl

/-- `frostThresholdSignature.aggregate` rejects with `.insufficientQuorum` iff the submitted quorum
has fewer than `params.threshold + 1` participants (`¬ Shamir.authorized params quorum`). -/
@[simp, scoped grind =]
theorem frostThresholdSignature_aggregate_eq_insufficientQuorum_iff (g : G)
    (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) (pk : G) (quorum : Finset Party)
    (commits : Party → FROST.CommitPair G) (vks : Party → G) (m : M)
    (shares : Party → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).aggregate pk quorum commits vks m shares =
        .insufficientQuorum ↔
      quorum.card < params.threshold + 1 := by
  simp only [frostThresholdSignature]
  split_ifs with hq
  · exact ⟨fun h => (by cases h), fun hlt => absurd hlt (Nat.not_lt.mpr hq)⟩
  · exact ⟨fun h => (by cases h), fun hlt => absurd hlt (Nat.not_lt.mpr hq)⟩
  · exact ⟨fun _ => Nat.lt_of_not_le hq, fun _ => rfl⟩

private theorem mem_support_frostKeyGen (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) {keys : ThresholdKeys Party G (ZMod q)}
    (hkeys :
      keys ∈ (ProbComp.eval (frostThresholdSignature g params H_bind H_sig).keyGen).support) :
    ∃ (sk : ZMod q) (r : Shamir.Randomness params),
      keys = ⟨sk • g,
        fun i => Shamir.share params r sk i • g,
        fun i => Shamir.share params r sk i⟩ := by
  dsimp only [frostThresholdSignature] at hkeys
  supp_cases hkeys with ⟨sk, r, rfl⟩
  exact ⟨sk, r, rfl⟩

/-- **FROST threshold correctness**: honest partial signatures pass `verifyShare` and aggregate to
a valid single-key Schnorr signature (`FROST.verify_aggregate_of_verifyShare`). -/
theorem frostThresholdSignature_correct (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).Correct := by
  intro keys hkeys quorum hq m nonces hnonces
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  have hcomm : ∀ i ∈ quorum, (nonces i).pub = FROST.commitNonces g (nonces i).sec := fun i hi => by
    have hni := hnonces i hi
    dsimp only [frostThresholdSignature] at hni
    supp_cases hni with ⟨np, hEq⟩
    rw [hEq]
  set commits : Party → FROST.CommitPair G := fun k => (nonces k).pub
  set ρ : Party → ZMod q := fun j => H_bind (sk • g) j quorum commits m
  set R : G := FROST.groupCommit quorum commits ρ
  set c : ZMod q := H_sig R (sk • g) m
  set shares : Party → ZMod q := fun i =>
    FROST.partialSign (nonces i).sec (ρ i) (FROST.shamirWeight params quorum i)
      (Shamir.share params r sk i) c
  have hverShares : ∀ i ∈ quorum,
      FROST.verifyShare g (commits i) (ρ i) (FROST.shamirWeight params quorum i) c
        (Shamir.share params r sk i • g) (shares i) := fun i hi => by
    dsimp only [commits, shares]
    rw [hcomm i hi]
    exact FROST.verifyShare_partialSign g (nonces i).sec _ _ _ _
  have hnotBad : ¬ (frostBadShares g params H_bind H_sig (sk • g) quorum commits
      (fun i => Shamir.share params r sk i • g) m shares).Nonempty := by
    rintro ⟨j, hj⟩
    rw [mem_frostBadShares_iff] at hj
    exact hj.2 (hverShares j hj.1)
  refine ⟨fun i hi => by
      simp only [frostThresholdSignature, decide_eq_true_eq]
      exact hverShares i hi,
    FROST.aggregate quorum R shares, ?_, ?_⟩
  · have hq' : params.threshold + 1 ≤ quorum.card := hq
    simp only [frostThresholdSignature, hq', ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h => absurd h hnotBad
  · simp only [frostThresholdSignature_verify, decide_eq_true_eq]
    exact FROST.verify_aggregate_of_verifyShare g H_sig (sk • g) m quorum commits ρ _ _
      (fun i => Shamir.share params r sk i • g)
      (FROST.sum_shamirWeight_smul_vk params r sk hq g) hverShares

/-- Honest FROST threshold signing verifies with exact real probability `1`. -/
theorem frostThresholdSignature_honest_prob_one (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) {quorum : Finset Party} (hq : Shamir.authorized params quorum)
    (m : M) :
    Pr[(frostThresholdSignature g params H_bind H_sig).honestExperiment quorum m] = 1 :=
  ThresholdSignature.prob_honestExperiment_of_correct
    (frostThresholdSignature_correct g params H_bind H_sig) hq m

/-- **FROST identifiable abort, minimum-quorum enforcement, and robust aggregation**: sub-threshold
quorums (`quorum.card < params.threshold + 1`) are rejected with `.insufficientQuorum`, `.blame
culprits` occurs only on authorized quorums and identifies only misbehaving signers failing
`verifyShare`, every invalid share on an authorized quorum is blamed, and every `.signature` comes
from an authorized quorum and passes `FROST.verify`. -/
theorem frostThresholdSignature_identifiableAbort (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).IdentifiableAbort := by
  intro keys hkeys quorum commits m shares
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  set vks : Party → G := fun i => Shamir.share params r sk i • g
  set bad := frostBadShares g params H_bind H_sig (sk • g) quorum commits vks m shares
  refine ⟨by grind, ?_, ?_, ?_⟩
  · intro culprits hagg
    simp only [frostThresholdSignature] at hagg
    split_ifs at hagg with hq hbad
    cases hagg
    refine ⟨hq, hbad, fun j hj => ((mem_frostBadShares_iff ..).mp hj).1, fun j hj => ?_⟩
    simp only [frostThresholdSignature, decide_eq_false_iff_not]
    exact ((mem_frostBadShares_iff ..).mp hj).2
  · intro hq j hj hfail
    have hq' : params.threshold + 1 ≤ quorum.card := hq
    simp only [frostThresholdSignature, decide_eq_false_iff_not] at hfail
    have hjbad : j ∈ bad := (mem_frostBadShares_iff ..).mpr ⟨hj, hfail⟩
    refine ⟨bad, ?_, hjbad⟩
    simp only [frostThresholdSignature, hq', ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h => absurd ⟨j, hjbad⟩ h
  · intro sig hagg
    simp only [frostThresholdSignature] at hagg
    split_ifs at hagg with hq hbad
    cases hagg
    have hall : ∀ i ∈ quorum,
        FROST.verifyShare g (commits i) (H_bind (sk • g) i quorum commits m)
          (FROST.shamirWeight params quorum i)
          (H_sig (FROST.groupCommit quorum commits (fun j => H_bind (sk • g) j quorum commits m))
            (sk • g) m) (vks i) (shares i) := fun i hi => by
      by_contra hnot
      exact hbad ⟨i, (mem_frostBadShares_iff ..).mpr ⟨hi, hnot⟩⟩
    refine ⟨hq, ?_⟩
    simp only [frostThresholdSignature_verify, decide_eq_true_eq]
    exact FROST.verify_aggregate_of_verifyShare g H_sig (sk • g) m quorum commits _ _ _ vks
      (FROST.sum_shamirWeight_smul_vk params r sk hq g) hall

/-- **FROST unique single-fault blame**: if signer `j ∈ quorum` submits an invalid partial
signature while all other `i ∈ quorum \ {j}` submit valid shares, `aggregate` returns `.blame {j}`
and the raw unguarded aggregate fails `FROST.verify`. -/
theorem frostThresholdSignature_singleFault_blame (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) {keys : ThresholdKeys Party G (ZMod q)}
    (hkeys : keys ∈ (ProbComp.eval (frostThresholdSignature g params H_bind H_sig).keyGen).support)
    {quorum : Finset Party} (hq : Shamir.authorized params quorum)
    {j : Party} (hj : j ∈ quorum) (commits : Party → FROST.CommitPair G) (m : M)
    (shares : Party → ZMod q)
    (hothers : ∀ i ∈ quorum, i ≠ j →
      (frostThresholdSignature g params H_bind H_sig).verifyShare keys.groupPk quorum commits m i
        (keys.verShares i) (shares i) = true)
    (hbad : (frostThresholdSignature g params H_bind H_sig).verifyShare keys.groupPk quorum
      commits m j (keys.verShares j) (shares j) = false) :
    (frostThresholdSignature g params H_bind H_sig).aggregate keys.groupPk quorum commits
        keys.verShares m shares = .blame {j} ∧
      (frostThresholdSignature g params H_bind H_sig).verify keys.groupPk m
        (FROST.aggregate quorum
          (FROST.groupCommit quorum commits (fun i => H_bind keys.groupPk i quorum commits m))
          shares) = false := by
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  set vks : Party → G := fun i => Shamir.share params r sk i • g
  simp only [frostThresholdSignature, decide_eq_true_eq, decide_eq_false_iff_not] at hothers hbad
  have hfilter :
      frostBadShares g params H_bind H_sig (sk • g) quorum commits vks m shares = {j} := by
    ext i
    simp only [mem_frostBadShares_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hi, hfail⟩ => by_contra fun hne => hfail (hothers i hi hne),
      fun hEq => hEq ▸ ⟨hj, hbad⟩⟩
  have hq' : params.threshold + 1 ≤ quorum.card := hq
  refine ⟨by simp only [frostThresholdSignature, hq', hfilter, Finset.singleton_nonempty,
    ↓reduceIte], ?_⟩
  simp only [frostThresholdSignature_verify, decide_eq_false_iff_not]
  rw [FROST.verify_aggregate_iff_verifyShare_of_others g H_sig (sk • g) m quorum hj
    commits (fun i => H_bind (sk • g) i quorum commits m)
    (FROST.shamirWeight params quorum) shares vks
    (FROST.sum_shamirWeight_smul_vk params r sk hq g) hothers]
  exact hbad

/-! #### Checked Boundary Witness: FROST Threshold Violation (`≥ t` vs `< t` Corruptions) -/

/-- Explicit zero-query adversary corrupting an authorized coalition `C`, reconstructing `sk` via
Shamir interpolation, and forging a valid Schnorr signature on `targetMsg`. -/
@[expose] noncomputable def frostThresholdViolationAdversary (g : G)
    (params : Shamir.Params (ZMod q) Party) (H_sig : G → G → M → ZMod q)
    (C : Finset Party) (r_forge : ZMod q) (targetMsg : M) :
    ThresholdSignature.StaticForger Party G (ZMod q) M (FROST.CommitPair G) (ZMod q)
      (FROST.Sig G q) Unit where
  corruptChoose := pure ⟨C, ()⟩
  forge _ groupPk _ corruptShares :=
    let skRecon : ZMod q :=
      Shamir.reconstruct params C (fun i : C => (corruptShares i.val).getD 0)
    let R : G := r_forge • g
    pure ⟨targetMsg, ⟨R, r_forge + H_sig R groupPk targetMsg * skRecon⟩⟩

/-- **Checked threshold-violation witness (exact advantage = 1)**: admitting any authorized corrupt
coalition `C` (`params.threshold + 1 ≤ C.card` and `C.card < corruptCap`) lets
`frostThresholdViolationAdversary` forge any message with zero signing-oracle queries and exact
advantage `= 1`. -/
theorem frost_thresholdViolation_forgery_advantage_one [DecidableEq M] (g : G)
    (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q)
    {C : Finset Party} (hC : Shamir.authorized params C)
    {corruptCap : ℕ} (hcap : C.card < corruptCap)
    (r_forge : ZMod q) (targetMsg : M) :
    Game.advantage
      (ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsUfCmaExperimentWithCap
        corruptCap (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)))
      (PMF.pure false) = 1 := by
  have heval :
      ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsUfCmaExperimentWithCap
        corruptCap (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)) =
      PMF.pure true := by
    simp only [ThresholdSignature.tsUfCmaExperimentWithCap, frostThresholdViolationAdversary,
      pure_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
    have hrecon :
        Shamir.reconstruct params C
            (fun i : C =>
              (Threshold.Signature.corruptKeys C (fun j => Shamir.share params r sk j)
                i.val).getD 0) = sk := by
      have hfun : (fun i : C =>
          (Threshold.Signature.corruptKeys C (fun j => Shamir.share params r sk j)
            i.val).getD 0) = fun i : C => Shamir.share params r sk i.val := by
        funext i
        simp only [Threshold.Signature.corruptKeys, i.property, ↓reduceIte, Option.getD_some]
      rw [hfun]
      exact Shamir.reconstruct_share_eq_secret params r sk hC
    have hver : FROST.verify g H_sig (sk • g) targetMsg
        ⟨r_forge • g, r_forge + H_sig (r_forge • g) (sk • g) targetMsg * sk⟩ := by
      simp only [FROST.verify, add_smul, mul_smul]
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      ThresholdSignature.TSOracleState.empty, List.not_mem_nil, not_false_eq_true, hcap,
      decide_true, Bool.and_true, hrecon, frostThresholdSignature_verify, hver]
  rw [heval, Game.advantage_pure_of_ne (by decide)]

/-- **Threshold boundary guard check (exact advantage = 0)**: under the strict `< t` guard of
`tsUfCmaExperiment`, any authorized corrupt coalition (`params.threshold + 1 ≤ C.card`) is
rejected with exact advantage `= 0`, instantiating
`ThresholdSignature.tsUfCmaExperimentWithCap_advantage_zero_of_cap_le`. -/
theorem frost_thresholdViolation_rejected_under_strict_guard [DecidableEq M] (g : G)
    (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q)
    {C : Finset Party} (hC : params.threshold + 1 ≤ C.card)
    (r_forge : ZMod q) (targetMsg : M) :
    Game.advantage
      (ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsUfCmaExperiment
        (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)))
      (PMF.pure false) = 0 :=
  ThresholdSignature.tsUfCmaExperimentWithCap_advantage_zero_of_cap_le
    (frostThresholdSignature g params H_bind H_sig)
    (frostThresholdSignature g params H_bind H_sig).threshold
    (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)
    fun choice hchoice => by
      simp only [frostThresholdViolationAdversary, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hchoice
      subst hchoice
      simpa only [frostThresholdSignature_threshold] using hC

end FROSTWiring

/-! ### 9. Interactive Oracle Boundary and Finite-Field Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete non-vacuity witness for RFC 9591 `H1`–`H5` fixed-context concatenation and bit-level
separation. -/
private example :
    let ctx : List Byte := [⟨70, by decide⟩, ⟨82, by decide⟩, ⟨79, by decide⟩]
    let p : List Byte := [⟨1, by decide⟩, ⟨2, by decide⟩]
    let suite : RFC9591HashSuite 11 :=
      ⟨ctx, id, fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11)⟩
    rfc9591H1Input ctx p ≠ rfc9591H2Input ctx p ∧
    rfc9591H2Input ctx p ≠ rfc9591H3Input ctx p ∧
    rfc9591H3Input ctx p ≠ rfc9591H4Input ctx p ∧
    rfc9591H4Input ctx p ≠ rfc9591H5Input ctx p ∧
    bytesToBitsBE (rfc9591H1Input ctx p) ≠ bytesToBitsBE (rfc9591H2Input ctx p) ∧
    suite.H3 p ≠ suite.H1 p ∧
    suite.H3 p ≠ suite.H2 p := by
  refine ⟨rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    fun h => by
      obtain ⟨hdom, _⟩ := bytesToBitsBE_rfc9591Concat_injective h
      exact (by decide : RFC9591HashDomain.H1 ≠ .H2) hdom,
    by decide, by decide⟩

/-- Interactive boundary witness for `BlindSignature.omufOracle` (`BlindSchnorr` over `ZMod 7`):
executes `openSession` → `completeSession` → duplicate `completeSession` (observing `.rejected`),
confirms the honest unblinded signature verifies with `completed = 1` and `openSessions = []`, and
confirms `omufExperiment` rejects that single signature (`advantage = 0`). -/
private example (A : BlindSignature.BlindnessAdversary (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)
    (ZMod 7) (BlindSchnorr.Sig (ZMod 7) 7) Unit Unit) :
    let H : ZMod 7 → ZMod 7 → ZMod 7 := fun R m => R + m
    let B := blindSchnorrBlindSignature (q := 7) (G := ZMod 7) (1 : ZMod 7) H
    let bf : BlindSchnorr.BlindFactor 7 := ⟨1, 2⟩
    let adv : BlindSignature.OMUFAdversary (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)
        (BlindSchnorr.Sig (ZMod 7) 7) := fun pk => do
      let r₁ ← ProbOracleComp.query .openSession
      match r₁ with
      | .opened sid cmt =>
          let chal := BlindSchnorr.blindChallenge H (1 : ZMod 7) pk cmt (3 : ZMod 7) bf
          let r₂ ← ProbOracleComp.query (.completeSession sid chal)
          let r₃ ← ProbOracleComp.query (.completeSession sid chal)
          match r₂, r₃ with
          | .responded resp, .rejected =>
              match B.userUnblind pk (3 : ZMod 7) cmt bf chal resp with
              | some sig => pure [⟨(3 : ZMod 7), sig⟩]
              | none => pure []
          | _, _ => pure []
      | _ => pure []
    Pr[B.correctnessExperiment (3 : ZMod 7)] = 1 ∧
    (B.toSignatureScheme (· • (1 : ZMod 7))).Correct ∧
    Game.advantage (ProbComp.eval (B.blindnessExperiment A false))
      (ProbComp.eval (B.blindnessExperiment A true)) = 0 ∧
    (∀ kp ∈ (ProbComp.eval B.keyGen).support,
      ∀ out ∈ (ProbComp.eval (((adv kp.pk).runState (B.omufOracle kp.sk)).run
        (BlindSignature.OMUFOracleState.empty (ZMod 7)))).support,
        out.1.length = 1 ∧ (∀ p ∈ out.1, B.verify kp.pk p.msg p.sig = true) ∧
        out.2.completed = 1 ∧ out.2.openSessions = []) ∧
    Game.advantage (ProbComp.eval (B.omufExperiment adv)) (PMF.pure false) = 0 ∧
    B.omufAccept (2 : ZMod 7) 0 [⟨3, ⟨1, 2⟩⟩, ⟨3, ⟨1, 2⟩⟩] = false := by
  intro H B bf adv
  have hrun : ∀ kp ∈ (ProbComp.eval B.keyGen).support,
      ∀ out ∈ (ProbComp.eval (((adv kp.pk).runState (B.omufOracle kp.sk)).run
        (BlindSignature.OMUFOracleState.empty (ZMod 7)))).support,
        out.1.length = 1 ∧ (∀ p ∈ out.1, B.verify kp.pk p.msg p.sig = true) ∧
        out.2.completed = 1 ∧ out.2.openSessions = [] := by
    intro kp hkp out hout
    dsimp only [B, blindSchnorrBlindSignature] at hkp
    supp_cases hkp with ⟨sk, rfl⟩
    simp only [adv, ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      BlindSignature.OMUFOracleState.empty] at hout
    supp_cases hout with ⟨r1, hr1, hrest⟩
    simp only [StateT.run, BlindSignature.omufOracle, B, blindSchnorrBlindSignature] at hr1
    supp_cases hr1 with ⟨cm, ⟨k, rfl⟩, rfl⟩
    have hvb := BlindSchnorr.verifyBlind_honest (1 : ZMod 7) sk k
      (BlindSchnorr.blindChallenge H (1 : ZMod 7) (sk • 1) (k • 1) 3 bf)
    have hv := BlindSchnorr.verify_honest (1 : ZMod 7) H sk k 3 bf
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind] at hrest
    simp only [StateT.run, BlindSignature.omufOracle, B, blindSchnorrBlindSignature,
      takeOpenSession_cons_self, takeOpenSession_nil, pure_bind, hvb, ↓reduceIte,
      ProbOracleComp.runState_pure] at hrest
    rw [show (pure _ : StateT _ ProbComp _) _ = pure (_, _) from rfl] at hrest
    supp_cases hrest with rfl
    simp only [List.length_singleton, List.mem_singleton, forall_eq, B,
      blindSchnorrBlindSignature_verify, decide_eq_true_eq, hv, and_self]
  refine ⟨blindSchnorrBlindSignature_prob_correct (1 : ZMod 7) H (3 : ZMod 7),
    blindSchnorrBlindSignature_toSignatureScheme_correct (1 : ZMod 7) H,
    blindSchnorrBlindSignature_blindness_advantage_zero (1 : ZMod 7) (by decide)
      (by simp only [ZMod.card]) H A,
    hrun, ?_, ?_⟩
  · have heval : ProbComp.eval (B.omufExperiment adv) = PMF.pure false := by
      simp only [BlindSignature.omufExperiment, ProbComp.eval_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
      obtain ⟨hlen, _, hcomp, _⟩ := hrun kp hkp out hout
      simp only [BlindSignature.omufAccept, hlen, hcomp, lt_irrefl, decide_false, Bool.false_and,
        ProbComp.eval_pure]
    rw [heval, Game.advantage_self]
  · simp only [BlindSignature.omufAccept]
    decide

/-- Interactive boundary witness for `MultiSignature.rogueKeyOracle` (`MuSig2` vs `naiveMultiSig`
over `ZMod 7`): executes `openSession` → `completeSession` → duplicate `completeSession` (observing
`.rejected`), confirms the combined signature verifies while recording `(keyAgg pks, msg)`, and
confirms `rogueKeyEufCmaExperiment` rejects that replayed pair (`advantage = 0`). -/
private example :
    let H_agg : (Fin 2 → ZMod 7) → ZMod 7 → ZMod 7 := fun pks pk => pks 0 + 2 * pks 1 + pk
    let H_non : ZMod 7 → (Fin 2 → ZMod 7) → ZMod 7 → ZMod 7 := fun pk R m => pk + R 0 + R 1 + m
    let H_sig : ZMod 7 → ZMod 7 → ZMod 7 → ZMod 7 := fun pk R m => pk + R + m
    let MS := musig2MultiSignature (q := 7) (n := 2) (ν := 2) (1 : ZMod 7) H_agg H_non H_sig
    let sk₁ : ZMod 7 := 3
    let r₁ : Fin 2 → ZMod 7 := fun _ => 2
    let otherNonces : Fin 2 → Fin 2 → ZMod 7 := fun _ j => r₁ j • (1 : ZMod 7)
    let adv : MultiSignature.RogueKeyAdversary 2 (ZMod 7) (ZMod 7) (Fin 2 → ZMod 7) (ZMod 7)
        (AdaptorSig.SchnorrSig (ZMod 7) 7) := fun pkStar => do
      let pks : Fin 2 → ZMod 7 := ![pkStar, sk₁ • (1 : ZMod 7)]
      let res₁ ← ProbOracleComp.query .openSession
      match res₁ with
      | .opened sid honestNonce =>
          let res₂ ← ProbOracleComp.query (.completeSession sid pks 0 otherNonces (4 : ZMod 7))
          let res₃ ← ProbOracleComp.query (.completeSession sid pks 0 otherNonces (4 : ZMod 7))
          let fullNonces := Function.update otherNonces 0 honestNonce
          match res₂, res₃ with
          | .responded ps₀, .rejected =>
              let ps₁ := MS.partialSign pks fullNonces (4 : ZMod 7) 1 r₁ sk₁
              pure ⟨pks, 0, (4 : ZMod 7), MS.aggregate pks fullNonces (4 : ZMod 7) ![ps₀, ps₁]⟩
          | _, _ => pure ⟨pks, 0, (4 : ZMod 7), ⟨0, 0⟩⟩
      | _ => pure ⟨pks, 0, (4 : ZMod 7), ⟨0, 0⟩⟩
    Pr[MS.honestExperiment (4 : ZMod 7)] = 1 ∧
    Game.advantage
      (ProbComp.eval ((naiveMultiSig (q := 7) (n := 2) (1 : ZMod 7)
        H_sig).rogueKeyEufCmaExperiment
          (naiveRogueKeyAdversary (1 : ZMod 7) H_sig (0 : Fin 2) (1 : Fin 2) 5 3 4)))
      (PMF.pure false) = 1 ∧
    (∀ kp ∈ (ProbComp.eval MS.keyGen).support,
      ∀ out ∈ (ProbComp.eval (((adv kp.pk).runState (MS.rogueKeyOracle kp)).run
        (MultiSignature.RogueKeyOracleState.empty (ZMod 7) (ZMod 7)
          (Fin 2 → ZMod 7) (Fin 2 → ZMod 7)))).support,
        MS.verify (MS.keyAgg out.1.pks) out.1.msg out.1.sig = true ∧
        out.2.openSessions = [] ∧
        ⟨MS.keyAgg out.1.pks, out.1.msg⟩ ∈ out.2.queried) ∧
    Game.advantage (ProbComp.eval (MS.rogueKeyEufCmaExperiment adv)) (PMF.pure false) = 0 := by
  intro H_agg H_non H_sig MS sk₁ r₁ otherNonces adv
  have hrun : ∀ kp ∈ (ProbComp.eval MS.keyGen).support,
      ∀ out ∈ (ProbComp.eval (((adv kp.pk).runState (MS.rogueKeyOracle kp)).run
        (MultiSignature.RogueKeyOracleState.empty (ZMod 7) (ZMod 7)
          (Fin 2 → ZMod 7) (Fin 2 → ZMod 7)))).support,
        MS.verify (MS.keyAgg out.1.pks) out.1.msg out.1.sig = true ∧
        out.2.openSessions = [] ∧
        ⟨MS.keyAgg out.1.pks, out.1.msg⟩ ∈ out.2.queried := by
    intro kp hkp out hout
    dsimp only [MS, musig2MultiSignature] at hkp
    supp_cases hkp with ⟨sk₀, rfl⟩
    simp only [adv, ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      MultiSignature.RogueKeyOracleState.empty] at hout
    supp_cases hout with ⟨r1, hr1, hrest⟩
    simp only [StateT.run, MultiSignature.rogueKeyOracle, MS, musig2MultiSignature] at hr1
    supp_cases hr1 with ⟨np, ⟨r₀, rfl⟩, rfl⟩
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind] at hrest
    simp only [StateT.run, MultiSignature.rogueKeyOracle, MS, musig2MultiSignature,
      Matrix.cons_val_zero, ↓reduceIte, takeOpenSession_cons_self, takeOpenSession_nil,
      pure_bind, ProbOracleComp.runState_pure] at hrest
    rw [show (pure _ : StateT _ ProbComp _) _ = pure (_, _) from rfl] at hrest
    supp_cases hrest with rfl
    have hsk : ∀ i : Fin 2, (![sk₀ • (1 : ZMod 7), sk₁ • (1 : ZMod 7)] : Fin 2 → ZMod 7) i =
        (![sk₀, sk₁] : Fin 2 → ZMod 7) i • (1 : ZMod 7) := fun i => by fin_cases i <;> rfl
    have hR : ∀ (i : Fin 2) (j : Fin 2),
        Function.update otherNonces 0 (fun j => r₀ j • (1 : ZMod 7)) i j =
          (![r₀, r₁] : Fin 2 → Fin 2 → ZMod 7) i j • (1 : ZMod 7) := fun i j => by
      fin_cases i <;> rfl
    have hps :
        (![MuSig.musig2PartialSig H_agg H_non H_sig ![sk₀ • 1, sk₁ • 1]
              (Function.update otherNonces 0 fun j => r₀ j • 1) 4 0 r₀ sk₀,
            MuSig.musig2PartialSig H_agg H_non H_sig ![sk₀ • 1, sk₁ • 1]
              (Function.update otherNonces 0 fun j => r₀ j • 1) 4 1 r₁ sk₁] : Fin 2 → ZMod 7) =
        fun i => MuSig.musig2PartialSig H_agg H_non H_sig ![sk₀ • 1, sk₁ • 1]
          (Function.update otherNonces 0 fun j => r₀ j • 1) 4 i (![r₀, r₁] i) (![sk₀, sk₁] i) :=
      funext fun i => by fin_cases i <;> rfl
    refine ⟨?_, rfl, List.mem_singleton.mpr rfl⟩
    simp only [MS, musig2MultiSignature, decide_eq_true_eq, hps]
    exact MuSig.verify_musig2Aggregate_honest (1 : ZMod 7) H_agg H_non H_sig _ _ _ _ 4 hsk hR
  refine ⟨musig2MultiSignature_honest_prob_one (1 : ZMod 7) H_agg H_non H_sig (4 : ZMod 7),
    naiveMultiSig_rogueKey_attack_advantage_one (1 : ZMod 7) H_sig (by decide) 5 3 4, hrun, ?_⟩
  have heval : ProbComp.eval (MS.rogueKeyEufCmaExperiment adv) = PMF.pure false := by
    simp only [MultiSignature.rogueKeyEufCmaExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨_, _, hq⟩ := hrun kp hkp out hout
    simp only [hq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and,
      ProbComp.eval_pure]
  rw [heval, Game.advantage_self]

/-- Concrete non-vacuity witness for 2-of-3 `ThresholdSignature` (`FROST` over `ZMod 11`) wired
via `frostThresholdSignatureOfSuite`. -/
private example :
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 11) (by decide) (by decide)
    let suite : RFC9591HashSuite 11 :=
      ⟨[⟨70, by decide⟩, ⟨82, by decide⟩], id,
        fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11)⟩
    let toByte (x : ZMod 11) : List Byte := [⟨x.val, Nat.lt_trans x.val_lt (by decide)⟩]
    let TS := frostThresholdSignatureOfSuite (q := 11) (G := ZMod 11) (1 : ZMod 11) params suite
      toByte (fun _ commits => toByte (commits 0).D ++ toByte (commits 0).E) toByte
      (fun i => [⟨i.val + 1, by omega⟩])
    let quorum : Finset (Fin 3) := {0, 1}
    Pr[TS.honestExperiment quorum (5 : ZMod 11)] = 1 ∧
    TS.IdentifiableAbort ∧
    Game.advantage (ProbComp.eval (TS.tsUfCmaExperimentWithCap 3
      (frostThresholdViolationAdversary (1 : ZMod 11) params
        (fun R pk m => suite.frostChallenge (toByte R) (toByte pk) (toByte m)) quorum 6 5)))
      (PMF.pure false) = 1 ∧
    Game.advantage (ProbComp.eval (TS.tsUfCmaExperiment
      (frostThresholdViolationAdversary (1 : ZMod 11) params
        (fun R pk m => suite.frostChallenge (toByte R) (toByte pk) (toByte m)) quorum 6 5)))
      (PMF.pure false) = 0 := by
  intro params suite toByte TS quorum
  have hauth : Shamir.authorized params quorum := by
    simp only [Shamir.authorized]
    decide
  exact ⟨frostThresholdSignature_honest_prob_one (1 : ZMod 11) params _ _ hauth (5 : ZMod 11),
    frostThresholdSignature_identifiableAbort (1 : ZMod 11) params _ _,
    frost_thresholdViolation_forgery_advantage_one (1 : ZMod 11) params _ _ hauth (by decide) 6 5,
    frost_thresholdViolation_rejected_under_strict_guard (1 : ZMod 11) params _ _ hauth 6 5⟩

/-- Positive and negative minimum-quorum aggregation regression witness for 2-of-3 `FROST` over
`ZMod 11` wired via `frostThresholdSignatureOfSuite` (`TS.threshold = 2`, IRTF RFC 9591,
Sections 5 and 5.3):
1. **Authorized 2-of-3 quorum `{0, 1}` (positive):** honest partial signatures pass `TS.verifyShare`
   and `TS.aggregate` emits `.signature sig` satisfying `TS.verify pk m sig = true`.
2. **Empty quorum `∅` (negative):** `TS.aggregate` rejects with `.insufficientQuorum` (never
   emitting `.signature`, whereas `⟨0, 0⟩` fails `TS.verify pk m ⟨0, 0⟩ = false`).
3. **Honest single-signer quorum `{0}` (negative):** signer `0`'s honest partial signature passes
   `TS.verifyShare = true`, yet `TS.aggregate` rejects with `.insufficientQuorum` (never emitting
   `.signature`). -/
private example :
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 11) (by decide) (by decide)
    let suite : RFC9591HashSuite 11 :=
      ⟨[⟨70, by decide⟩, ⟨82, by decide⟩], id,
        fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11)⟩
    let toByte (x : ZMod 11) : List Byte := [⟨x.val, Nat.lt_trans x.val_lt (by decide)⟩]
    let TS := frostThresholdSignatureOfSuite (q := 11) (G := ZMod 11) (1 : ZMod 11) params suite
      toByte (fun _ commits => toByte (commits 0).D ++ toByte (commits 0).E) toByte
      (fun i => [⟨i.val + 1, by omega⟩])
    let sk : ZMod 11 := 4
    let r : Shamir.Randomness params := fun _ => 2
    let pk : ZMod 11 := sk • (1 : ZMod 11)
    let vks : Fin 3 → ZMod 11 := fun j => Shamir.share params r sk j • (1 : ZMod 11)
    let np : FROST.NoncePair 11 := ⟨1, 1⟩
    let commits : Fin 3 → FROST.CommitPair (ZMod 11) := fun _ => FROST.commitNonces (1 : ZMod 11) np
    let m : ZMod 11 := 6
    let quorum2 : Finset (Fin 3) := {0, 1}
    let shares2 : Fin 3 → ZMod 11 := fun j =>
      TS.partialSign pk quorum2 commits m j np (Shamir.share params r sk j)
    let quorum1 : Finset (Fin 3) := {0}
    let shares1 : Fin 3 → ZMod 11 := fun j =>
      TS.partialSign pk quorum1 commits m j np (Shamir.share params r sk j)
    TS.threshold = 2 ∧
    (∀ i ∈ quorum2, TS.verifyShare pk quorum2 commits m i (vks i) (shares2 i) = true) ∧
    (∃ sig, TS.aggregate pk quorum2 commits vks m shares2 = .signature sig ∧
      TS.verify pk m sig = true) ∧
    TS.aggregate pk ∅ commits vks m shares1 = .insufficientQuorum ∧
    (∀ sig, TS.aggregate pk ∅ commits vks m shares1 ≠ .signature sig) ∧
    TS.verify pk m ⟨0, 0⟩ = false ∧
    TS.verifyShare pk quorum1 commits m 0 (vks 0) (shares1 0) = true ∧
    TS.aggregate pk quorum1 commits vks m shares1 = .insufficientQuorum ∧
    (∀ sig, TS.aggregate pk quorum1 commits vks m shares1 ≠ .signature sig) := by
  intro params suite toByte TS sk r pk vks np commits m quorum2 shares2 quorum1 shares1
  have hauth2 : Shamir.authorized params quorum2 := by
    simp only [Shamir.authorized]
    decide
  set ρ2 : Fin 3 → ZMod 11 := fun j =>
    suite.frostBindingFactor (toByte pk) (toByte (commits 0).D ++ toByte (commits 0).E)
      (toByte m) [⟨j.val + 1, by omega⟩]
  set R2 : ZMod 11 := FROST.groupCommit quorum2 commits ρ2
  have hver2 : ∀ i ∈ quorum2,
      FROST.verifyShare (1 : ZMod 11) (commits i) (ρ2 i) (FROST.shamirWeight params quorum2 i)
        (suite.frostChallenge (toByte R2) (toByte pk) (toByte m)) (vks i) (shares2 i) := fun i _ =>
    FROST.verifyShare_partialSign (1 : ZMod 11) np _ _ _ _
  have hnotBad2 : ¬ (frostBadShares (1 : ZMod 11) params
      (fun pk' i _ commits' m' =>
        suite.frostBindingFactor (toByte pk') (toByte (commits' 0).D ++ toByte (commits' 0).E)
          (toByte m') [⟨i.val + 1, by omega⟩])
      (fun R' pk' m' => suite.frostChallenge (toByte R') (toByte pk') (toByte m'))
      pk quorum2 commits vks m shares2).Nonempty := by
    rintro ⟨j, hj⟩
    rw [mem_frostBadShares_iff] at hj
    exact hj.2 (hver2 j hj.1)
  have hq2 : params.threshold + 1 ≤ quorum2.card := hauth2
  have hagg0 : TS.aggregate pk ∅ commits vks m shares1 = .insufficientQuorum := by
    simp [TS, params, Shamir.zmodShamirParams]
  have hagg1 : TS.aggregate pk quorum1 commits vks m shares1 = .insufficientQuorum := by
    simp [TS, quorum1, params, Shamir.zmodShamirParams]
  refine ⟨rfl, ?_, ⟨FROST.aggregate quorum2 R2 shares2, ?_, ?_⟩, hagg0, ?_, by decide, ?_, hagg1,
    ?_⟩
  · intro i hi
    simp only [TS, frostThresholdSignature, decide_eq_true_eq]
    exact hver2 i hi
  · simp only [TS, frostThresholdSignature, hq2, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h => absurd h hnotBad2
  · simp only [TS, frostThresholdSignature_verify, decide_eq_true_eq]
    exact FROST.verify_aggregate_of_verifyShare (1 : ZMod 11) _ pk m quorum2 commits ρ2 _ _ vks
      (FROST.sum_shamirWeight_smul_vk params r sk hauth2 (1 : ZMod 11)) hver2
  · intro _ h
    cases hagg0.symm.trans h
  · dsimp only [TS, frostThresholdSignatureOfSuite, frostThresholdSignature, commits, vks, shares1]
    rw [decide_eq_true_eq]
    exact FROST.verifyShare_partialSign (1 : ZMod 11) np _ _ _ _
  · intro _ h
    cases hagg1.symm.trans h

/-- Interactive boundary witness for `ThresholdSignature.tsSignOracle` (2-of-3 `FROST` over
`ZMod 11` wired via `frostThresholdSignatureOfSuite`): executes `openSession` → `completeSession` →
duplicate `completeSession` (observing `.rejected`), confirms honest shares aggregate to a valid
signature with `msg ∈ queriedMsgs` and `openSessions = []`, and confirms `tsUfCmaExperiment`
rejects that replayed message (`advantage = 0`). -/
private example :
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 11) (by decide) (by decide)
    let suite : RFC9591HashSuite 11 :=
      ⟨[⟨70, by decide⟩, ⟨82, by decide⟩], id,
        fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11)⟩
    let toByte (x : ZMod 11) : List Byte := [⟨x.val, Nat.lt_trans x.val_lt (by decide)⟩]
    let TS := frostThresholdSignatureOfSuite (q := 11) (G := ZMod 11) (1 : ZMod 11) params suite
      toByte (fun _ commits => toByte (commits 0).D ++ toByte (commits 0).E) toByte
      (fun i => [⟨i.val + 1, by omega⟩])
    let quorum : Finset (Fin 3) := {0, 1}
    let corrupt : Finset (Fin 3) := {2}
    let corruptCommits : Fin 3 → FROST.CommitPair (ZMod 11) := fun _ => ⟨0, 0⟩
    let forger : ThresholdSignature.StaticForger (Fin 3) (ZMod 11) (ZMod 11) (ZMod 11)
        (FROST.CommitPair (ZMod 11)) (ZMod 11) (FROST.Sig (ZMod 11) 11) Unit :=
      { corruptChoose := pure ⟨corrupt, ()⟩
        forge := fun _ groupPk vks _ => do
          let res₁ ← ProbOracleComp.query .openSession
          match res₁ with
          | .opened sid honestCommits =>
              let res₂ ← ProbOracleComp.query
                (.completeSession sid quorum (5 : ZMod 11) corruptCommits)
              let res₃ ← ProbOracleComp.query
                (.completeSession sid quorum (5 : ZMod 11) corruptCommits)
              let commits : Fin 3 → FROST.CommitPair (ZMod 11) := fun i =>
                match honestCommits i with
                | some c => c
                | none => corruptCommits i
              match res₂, res₃ with
              | .responded honestShares, .rejected =>
                  match TS.aggregate groupPk quorum commits vks (5 : ZMod 11)
                      (fun i => (honestShares i).getD 0) with
                  | .signature sig => pure ⟨(5 : ZMod 11), sig⟩
                  | .blame _ | .insufficientQuorum => pure ⟨(5 : ZMod 11), ⟨0, 0⟩⟩
              | _, _ => pure ⟨(5 : ZMod 11), ⟨0, 0⟩⟩
          | _ => pure ⟨(5 : ZMod 11), ⟨0, 0⟩⟩ }
    (∀ keys ∈ (ProbComp.eval TS.keyGen).support,
      ∀ out ∈ (ProbComp.eval (((forger.forge () keys.groupPk keys.verShares
        (Threshold.Signature.corruptKeys corrupt keys.secShares)).runState
          (TS.tsSignOracle corrupt keys)).run
            (ThresholdSignature.TSOracleState.empty (Fin 3) (ZMod 11)
              (FROST.NoncePair 11) (FROST.CommitPair (ZMod 11))))).support,
        TS.verify keys.groupPk out.1.msg out.1.sig = true ∧
        out.2.openSessions = [] ∧
        out.1.msg ∈ out.2.queriedMsgs) ∧
    Game.advantage (ProbComp.eval (TS.tsUfCmaExperiment forger)) (PMF.pure false) = 0 := by
  intro params suite toByte TS quorum corrupt corruptCommits forger
  have hauth : TS.threshold ≤ quorum.card := show 1 + 1 ≤ quorum.card by decide
  have hrun : ∀ keys ∈ (ProbComp.eval TS.keyGen).support,
      ∀ out ∈ (ProbComp.eval (((forger.forge () keys.groupPk keys.verShares
        (Threshold.Signature.corruptKeys corrupt keys.secShares)).runState
          (TS.tsSignOracle corrupt keys)).run (ThresholdSignature.TSOracleState.empty ..))).support,
        TS.verify keys.groupPk out.1.msg out.1.sig = true ∧
        out.2.openSessions = [] ∧ out.1.msg ∈ out.2.queriedMsgs := by
    intro keys hkeys out hout
    simp only [forger, ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
      ThresholdSignature.TSOracleState.empty] at hout
    supp_cases hout with ⟨r1, hr1, hrest⟩
    simp only [StateT.run, ThresholdSignature.tsSignOracle] at hr1
    supp_cases hr1 with ⟨nonces, hnonces, rfl⟩
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind] at hrest
    simp only [StateT.run, ThresholdSignature.tsSignOracle, hauth, ↓reduceIte,
      takeOpenSession_cons_self, takeOpenSession_nil, pure_bind] at hrest
    set commits : Fin 3 → FROST.CommitPair (ZMod 11) := fun i =>
      if i ∈ corrupt then corruptCommits i else (nonces i).pub
    set shares : Fin 3 → ZMod 11 := fun i =>
      (if i ∈ quorum ∧ i ∉ corrupt then
        some (TS.partialSign keys.groupPk quorum commits 5 i (nonces i).sec (keys.secShares i))
      else none).getD 0
    have hcommEq : (fun i : Fin 3 =>
        match (if i ∈ corrupt then none else some (nonces i).pub) with
        | some c => c | none => corruptCommits i) = commits :=
      funext fun i => by by_cases hi : i ∈ corrupt <;> simp only [commits, hi, ↓reduceIte]
    obtain ⟨hquorum, hacc, _, hvalid⟩ :=
      frostThresholdSignature_identifiableAbort (1 : ZMod 11) params _ _ keys hkeys quorum
        commits (5 : ZMod 11) shares
    cases hagg : TS.aggregate keys.groupPk quorum commits keys.verShares 5 shares with
    | insufficientQuorum => exact absurd (hquorum.mp hagg) (Nat.not_lt.mpr hauth)
    | blame culprits =>
      obtain ⟨_, ⟨j, hj⟩, hsub, hfail⟩ := hacc culprits hagg
      obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen (1 : ZMod 11) params _ _ hkeys
      have hni := (ProbComp.mem_support_sampleEach_iff _ nonces).mp hnonces j
      supp_cases hni [TS, frostThresholdSignatureOfSuite, frostThresholdSignature] with ⟨np, hEq⟩
      have hjc : j ∉ corrupt :=
        Finset.disjoint_left.mp (by decide : Disjoint quorum corrupt) (hsub hj)
      have hfailj := hfail j hj
      simp only [shares, hsub hj, hjc, not_false_eq_true, and_self, ↓reduceIte, Option.getD_some,
        TS, frostThresholdSignature, decide_eq_false_iff_not, commits, hEq] at hfailj
      exact absurd (FROST.verifyShare_partialSign (1 : ZMod 11) np _ _ _ _) hfailj
    | signature sig =>
      simp only [hcommEq, hagg, ProbOracleComp.runState_pure] at hrest
      rw [show (pure _ : StateT _ ProbComp _) _ = pure (_, _) from rfl] at hrest
      supp_cases hrest with rfl
      exact ⟨(hvalid sig hagg).2, rfl, List.mem_singleton.mpr rfl⟩
  refine ⟨hrun, ?_⟩
  rw [show ProbComp.eval (TS.tsUfCmaExperiment forger) = PMF.pure false from by
    simp only [ThresholdSignature.tsUfCmaExperiment, ThresholdSignature.tsUfCmaExperimentWithCap,
      forger, pure_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    simp only [(hrun keys hkeys out hout).2.2, not_true_eq_false, decide_false, Bool.and_false,
      Bool.false_and, ProbComp.eval_pure], Game.advantage_self]

end NonVacuityWitnesses

end Cslib.Crypto.Protocols.Signatures
