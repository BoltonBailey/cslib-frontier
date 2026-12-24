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
import CslibFrontier.Crypto.Negligible.InversePolynomial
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
  (`naiveMultiSig_rogueKey_attack_advantage_one`, exact `= 1`), asymptotic `RogueKeyEUFCMA`
  refutation on `n κ = κ` with degenerate `n 0 = 0`, `MultiSignature.Correct` / `honestExperiment`
  `verifyPartial := false` refutation, multiset-freshness permutation-replay boundary and
  non-binding `keyAgg` committee-substitution forgery (`advantage = 1`, `¬ RogueKeyEUFCMA`), FROST
  threshold-violation boundary (`frost_thresholdViolation_forgery_advantage_one` `= 1` vs.
  `frost_thresholdViolation_rejected_under_strict_guard` `= 0`), FROST minimum-quorum aggregation
  boundary, `IdentifiableAbort` per-signer non-framing positive witness and `Commit × Bool`
  framing-wrapper refutation, per-party `tsSignOracle` interactive boundary witness and
  untrusted-coordinator tagged-commitment leak (`corrupt = ∅`, `advantage = 1`,
  `¬ StaticTSUFCMA`), and RFC 9591 Section 6.1/6.2/6.4 hash-suite checks.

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
  refine PMF.bind_congr_on_support _ _ _ fun ch? _ => ?_
  rcases ch? with _ | ch
  · rfl
  simp only [ProbComp.eval_bind]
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
  exact ⟨fun i => MuSig.musig2VerifyPartial_partialSig g H_agg H_non H_sig
      (fun j => (kps j).pk) (fun j => (nonces j).pub) m i (nonces i).sec (kps i).sk
      (hsk i) (hR i),
    MuSig.verify_musig2Aggregate_honest g H_agg H_non H_sig
      (fun i => (kps i).pk) (fun i => (kps i).sk) (fun i => (nonces i).pub)
      (fun i => (nonces i).sec) m hsk hR⟩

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
    pure (some ⟨MuSig.naiveRoguePks g (fun _ => pkStar) rogIdx x_rogue, honestIdx, targetMsg,
      AdaptorSig.schnorrSign g H_sig x_rogue targetMsg r_rogue⟩)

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

/-- **FROST identifiable abort, minimum-quorum enforcement, accurate blaming with per-signer
non-framing, and aggregation consistency**: sub-threshold quorums
(`quorum.card < params.threshold + 1`) are rejected with `.insufficientQuorum`, `.blame culprits`
occurs only on authorized quorums and blames only signers failing `verifyShare`, every invalid
share on an authorized quorum is blamed, every `.signature` comes from an authorized quorum and
passes `FROST.verify`, and on an authorized quorum every honest signer `i ∈ quorum` passes
`verifyShare` even under arbitrary peer commitments (non-framing). This captures accurate blaming
plus aggregation consistency, not fault-tolerant completion when a signer misbehaves. -/
theorem frostThresholdSignature_identifiableAbort (g : G) (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q) :
    (frostThresholdSignature g params H_bind H_sig).IdentifiableAbort := by
  intro keys hkeys quorum commits m shares
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen g params H_bind H_sig hkeys
  set vks : Party → G := fun i => Shamir.share params r sk i • g
  set bad := frostBadShares g params H_bind H_sig (sk • g) quorum commits vks m shares
  refine ⟨by grind, ?_, ?_, ?_, ?_⟩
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
  · intro _ i _ np hnp hcomm
    dsimp only [frostThresholdSignature] at hnp
    supp_cases hnp with ⟨n, rfl⟩
    simp only [frostThresholdSignature, hcomm, decide_eq_true_eq]
    exact FROST.verifyShare_partialSign g n _ _ _ _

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
    pure (some ⟨targetMsg, ⟨R, r_forge + H_sig R groupPk targetMsg * skRecon⟩⟩)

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
      (ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsStaticUfCmaExperimentWithCap
        corruptCap (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)))
      (PMF.pure false) = 1 := by
  have heval :
      ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsStaticUfCmaExperimentWithCap
        corruptCap (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)) =
      PMF.pure true := by
    simp only [ThresholdSignature.tsStaticUfCmaExperimentWithCap, frostThresholdViolationAdversary,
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
`tsStaticUfCmaExperiment`, any authorized corrupt coalition (`params.threshold + 1 ≤ C.card`) is
rejected with exact advantage `= 0`, instantiating
`ThresholdSignature.tsStaticUfCmaExperimentWithCap_advantage_zero_of_cap_le`. -/
theorem frost_thresholdViolation_rejected_under_strict_guard [DecidableEq M] (g : G)
    (params : Shamir.Params (ZMod q) Party)
    (H_bind : G → Party → Finset Party → (Party → FROST.CommitPair G) → M → ZMod q)
    (H_sig : G → G → M → ZMod q)
    {C : Finset Party} (hC : params.threshold + 1 ≤ C.card)
    (r_forge : ZMod q) (targetMsg : M) :
    Game.advantage
      (ProbComp.eval ((frostThresholdSignature g params H_bind H_sig).tsStaticUfCmaExperiment
        (frostThresholdViolationAdversary g params H_sig C r_forge targetMsg)))
      (PMF.pure false) = 0 :=
  ThresholdSignature.tsStaticUfCmaExperimentWithCap_advantage_zero_of_cap_le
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

/-- Concrete positive and negative witnesses for `RFC9591HashSuite` and fixed-context
concatenation `rfc9591Concat`:
1. **Section 6.2 `ofPrefixHash` (positive):** `H1`-`H5` fixed-context concatenation and bit-level
   domain separation.
2. **Section 6.4-style distinct `hashToScalar` (positive):** `hashToScalar` (modeling RFC 9380
   `hash_to_field` with `L = 48`) differs from `ofPrefixHash` on `H1` while matching `rawHash` on
   `H4`/`H5`.
3. **Section 6.1 Ed25519 unprefixed `H2` (negative):** with `ed25519Ctx` (23-byte
   `"FROST-ED25519-SHA512-v1"`) and unprefixed `challengeHash := toScalar ∘ rawHash`,
   `suite61.H2 (rfc9591H1Input ed25519Ctx p)` collides with `suite61.H1 p`, including inside a
   32-byte `RBytes` input to `frostChallenge`. -/
private example :
    let ctx : List Byte := [⟨70, by decide⟩, ⟨82, by decide⟩, ⟨79, by decide⟩]
    let p : List Byte := [⟨1, by decide⟩, ⟨2, by decide⟩]
    let toScalar : List Byte → ZMod 11 :=
      fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11)
    let suite62 : RFC9591HashSuite 11 := RFC9591HashSuite.ofPrefixHash ctx id toScalar
    let suite64 : RFC9591HashSuite 11 :=
      ⟨ctx, id, fun dst m => toScalar (⟨48, by decide⟩ :: (dst ++ m)),
        fun m => toScalar (⟨48, by decide⟩ :: ((ctx ++ RFC9591HashDomain.H2.tagBytes) ++ m))⟩
    let ed25519Ctx : List Byte := [0x46, 0x52, 0x4f, 0x53, 0x54, 0x2d, 0x45, 0x44, 0x32, 0x35,
      0x35, 0x31, 0x39, 0x2d, 0x53, 0x48, 0x41, 0x35, 0x31, 0x32, 0x2d, 0x76, 0x31]
    let suite61 : RFC9591HashSuite 11 :=
      ⟨ed25519Ctx, id, fun dst m => toScalar (dst ++ m), fun m => toScalar m⟩
    let suffix : List Byte := List.replicate 6 ⟨1, by decide⟩
    let RBytes : List Byte := ed25519Ctx ++ RFC9591HashDomain.H1.tagBytes ++ suffix
    rfc9591H1Input ctx p ≠ rfc9591H2Input ctx p ∧
    rfc9591H2Input ctx p ≠ rfc9591H3Input ctx p ∧
    rfc9591H3Input ctx p ≠ rfc9591H4Input ctx p ∧
    rfc9591H4Input ctx p ≠ rfc9591H5Input ctx p ∧
    bytesToBitsBE (rfc9591H1Input ctx p) ≠ bytesToBitsBE (rfc9591H2Input ctx p) ∧
    suite62.H3 p ≠ suite62.H1 p ∧
    suite62.H3 p ≠ suite62.H2 p ∧
    suite64.H1 p ≠ suite62.H1 p ∧
    suite64.H4 p = suite62.H4 p ∧
    RBytes.length = 32 ∧
    suite61.H2 (rfc9591H1Input ed25519Ctx p) = suite61.H1 p ∧
    suite61.frostChallenge RBytes p [⟨9, by decide⟩] =
      suite61.H1 (suffix ++ p ++ [⟨9, by decide⟩]) := by
  intro ctx p toScalar suite62 suite64 ed25519Ctx suite61 suffix RBytes
  refine ⟨rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    rfc9591Concat_ne_of_domain_ne (by decide) _ _,
    fun h => (by decide : RFC9591HashDomain.H1 ≠ .H2) (bytesToBitsBE_rfc9591Concat_injective h).1,
    by decide, by decide, by decide, rfl, by decide, rfl,
    by simp only [RFC9591HashSuite.frostChallenge, RFC9591HashSuite.H2, RFC9591HashSuite.H1,
      suite61, RBytes, List.append_assoc]⟩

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

private def musigTestHagg : (Fin 2 → ZMod 7) → ZMod 7 → ZMod 7 :=
  fun pks pk => pks 0 + 2 * pks 1 + pk

private def musigTestHnon : ZMod 7 → (Fin 2 → ZMod 7) → ZMod 7 → ZMod 7 :=
  fun pk R m => pk + R 0 + R 1 + m

private def musigTestHsig : ZMod 7 → ZMod 7 → ZMod 7 → ZMod 7 :=
  fun pk R m => pk + R + m

private noncomputable abbrev musigTestMS :=
  musig2MultiSignature (q := 7) (n := 2) (ν := 2) (1 : ZMod 7)
    musigTestHagg musigTestHnon musigTestHsig

private noncomputable def musigInteractiveAdv :
    MultiSignature.RogueKeyAdversary 2 (ZMod 7) (ZMod 7) (Fin 2 → ZMod 7) (ZMod 7)
      (AdaptorSig.SchnorrSig (ZMod 7) 7) := fun pkStar => do
  let r₁ : Fin 2 → ZMod 7 := fun _ => 2
  let otherNonces : Fin 2 → Fin 2 → ZMod 7 := fun _ j => r₁ j • (1 : ZMod 7)
  let pks : Fin 2 → ZMod 7 := ![pkStar, (3 : ZMod 7) • (1 : ZMod 7)]
  match ← ProbOracleComp.query .openSession with
  | .opened sid honestNonce =>
      let res₂ ← ProbOracleComp.query (.completeSession sid pks 0 otherNonces (4 : ZMod 7))
      let res₃ ← ProbOracleComp.query (.completeSession sid pks 0 otherNonces (4 : ZMod 7))
      let fullNonces := Function.update otherNonces 0 honestNonce
      match res₂, res₃ with
      | .responded ps₀, .rejected =>
          let ps₁ := musigTestMS.partialSign pks fullNonces (4 : ZMod 7) 1 r₁ (3 : ZMod 7)
          pure (some ⟨pks, 0, 4, musigTestMS.aggregate pks fullNonces 4 ![ps₀, ps₁]⟩)
      | _, _ => pure none
  | _ => pure none

private theorem musigTestMS_verify_two_party (sk₀ : ZMod 7) (r₀ : Fin 2 → ZMod 7) :
    let pks : Fin 2 → ZMod 7 := ![sk₀ • 1, (3 : ZMod 7) • 1]
    let fn : Fin 2 → Fin 2 → ZMod 7 :=
      Function.update (fun _ _ => (2 : ZMod 7) • 1) 0 fun j => r₀ j • 1
    musigTestMS.verify (musigTestMS.keyAgg pks) 4
      (musigTestMS.aggregate pks fn 4
        ![musigTestMS.partialSign pks fn 4 0 r₀ sk₀,
          musigTestMS.partialSign pks fn 4 1 (fun _ => 2) 3]) = true := by
  intro pks fn
  have hps : (![musigTestMS.partialSign pks fn 4 0 r₀ sk₀,
      musigTestMS.partialSign pks fn 4 1 (fun _ => 2) 3] : Fin 2 → ZMod 7) =
      fun i => musigTestMS.partialSign pks fn 4 i (![r₀, fun _ => 2] i) (![sk₀, 3] i) :=
    funext fun i => by fin_cases i <;> rfl
  rw [hps]
  simp only [musig2MultiSignature, decide_eq_true_eq]
  exact MuSig.verify_musig2Aggregate_honest (1 : ZMod 7) musigTestHagg musigTestHnon
    musigTestHsig _ _ _ _ 4 (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> rfl)

private theorem musigInteractiveAdv_run (kp : KeyPair (ZMod 7) (ZMod 7))
    (hkp : kp ∈ (ProbComp.eval musigTestMS.keyGen).support)
    {out : Option (MultiSignature.RogueKeyForgery 2 (ZMod 7) (ZMod 7)
        (AdaptorSig.SchnorrSig (ZMod 7) 7)) ×
      MultiSignature.RogueKeyOracleState (ZMod 7) (ZMod 7) (Fin 2 → ZMod 7) (Fin 2 → ZMod 7)}
    (hout : out ∈ (ProbComp.eval (((musigInteractiveAdv kp.pk).runState
      (musigTestMS.rogueKeyOracle kp)).run
        (MultiSignature.RogueKeyOracleState.empty ..))).support) :
    ∃ fg, out.1 = some fg ∧ musigTestMS.verify (musigTestMS.keyAgg fg.pks) fg.msg fg.sig = true
      ∧ out.2.openSessions = [] ∧
      ⟨MultiSignature.cosignerMultiset fg.pks, fg.msg⟩ ∈ out.2.queried := by
  supp_cases hkp [musig2MultiSignature] with ⟨sk₀, rfl⟩
  simp only [musigInteractiveAdv, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    StateT.run_bind, MultiSignature.RogueKeyOracleState.empty] at hout
  supp_cases hout with ⟨r1, hr1, hrest⟩
  supp_cases hr1 [StateT.run, MultiSignature.rogueKeyOracle, musig2MultiSignature] with
    ⟨np, ⟨r₀, rfl⟩, rfl⟩
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind] at hrest
  simp only [StateT.run, MultiSignature.rogueKeyOracle, musig2MultiSignature, Matrix.cons_val_zero,
    ↓reduceIte, takeOpenSession_cons_self, takeOpenSession_nil, pure_bind,
    ProbOracleComp.runState_pure] at hrest
  rw [show (pure _ : StateT _ ProbComp _) _ = pure (_, _) from rfl] at hrest
  supp_cases hrest with rfl
  exact ⟨_, rfl, musigTestMS_verify_two_party sk₀ r₀, rfl, List.mem_singleton.mpr rfl⟩

/-- Interactive boundary witness for `MultiSignature.rogueKeyOracle` (`MuSig2` vs `naiveMultiSig`
over `ZMod 7`): executes `openSession` → `completeSession` → duplicate `completeSession` (observing
`.rejected`), confirms the combined signature verifies while recording
`(cosignerMultiset pks, msg)`, and confirms `rogueKeyEufCmaExperiment` rejects that replayed pair
(`advantage = 0`). -/
private example :
    Pr[musigTestMS.honestExperiment (4 : ZMod 7)] = 1 ∧
    Game.advantage (ProbComp.eval ((naiveMultiSig (q := 7) (n := 2) (1 : ZMod 7)
        musigTestHsig).rogueKeyEufCmaExperiment
          (naiveRogueKeyAdversary (1 : ZMod 7) musigTestHsig (0 : Fin 2) (1 : Fin 2) 5 3 4)))
      (PMF.pure false) = 1 ∧
    Game.advantage (ProbComp.eval (musigTestMS.rogueKeyEufCmaExperiment musigInteractiveAdv))
      (PMF.pure false) = 0 := by
  refine ⟨musig2MultiSignature_honest_prob_one (1 : ZMod 7) _ _ _ 4,
    naiveMultiSig_rogueKey_attack_advantage_one (1 : ZMod 7) musigTestHsig (by decide) 5 3 4, ?_⟩
  rw [show ProbComp.eval (musigTestMS.rogueKeyEufCmaExperiment musigInteractiveAdv) =
      PMF.pure false from by
    simp only [MultiSignature.rogueKeyEufCmaExperiment, ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨fg, hEq, _, _, hq⟩ := musigInteractiveAdv_run kp hkp hout
    simp only [hEq, hq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and,
      ProbComp.eval_pure], Game.advantage_self]

/-- Positive and negative witness for `MultiSignature.Correct` and `honestExperiment` checking
`verifyPartial`: `musigTestMS` satisfies `Correct` with `Pr[honestExperiment 4] = 1`, whereas
replacing `verifyPartial` with `fun _ _ _ _ _ => false` breaks `Correct` and drops
`Pr[honestExperiment 4]` to `0` even though `verify ∘ aggregate` still succeeds. -/
private example :
    let badVP := { musigTestMS with verifyPartial := fun _ _ _ _ _ => false }
    musigTestMS.Correct ∧
    Pr[musigTestMS.honestExperiment (4 : ZMod 7)] = 1 ∧
    ¬ badVP.Correct ∧
    Pr[badVP.honestExperiment (4 : ZMod 7)] = 0 := by
  intro badVP
  refine ⟨musig2MultiSignature_correct (1 : ZMod 7) _ _ _,
    musig2MultiSignature_honest_prob_one (1 : ZMod 7) _ _ _ 4, ?_, ?_⟩
  · intro hcorr
    obtain ⟨kp, hkp⟩ := (ProbComp.eval musigTestMS.keyGen).support_nonempty
    obtain ⟨np, hnp⟩ := (ProbComp.eval musigTestMS.nonceGen).support_nonempty
    have hvp := (hcorr (fun _ => kp) (fun _ => hkp) (fun _ => np) (fun _ => hnp) 4).1 0
    simp only [badVP, Bool.false_eq_true] at hvp
  · have heval : ProbComp.eval (badVP.honestExperiment (4 : ZMod 7)) = PMF.pure false := by
      simp only [MultiSignature.honestExperiment, ProbComp.eval_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kps _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun nonces _ => ?_
      have hfalse : ¬ (∀ _ : Fin 2, false = true) := fun h => Bool.false_ne_true (h 0)
      simp only [badVP, hfalse, decide_false, Bool.false_and, ProbComp.eval_pure]
    rw [← Experiment.coe_succProbability, Experiment.succProbability,
      Game.succProbability_eq_zero_iff.mpr heval, NNReal.coe_zero]

private noncomputable def musigIgnoreTagMS :
    MultiSignature 2 (ZMod 7 × Bool) (ZMod 7) (ZMod 7) (Fin 2 → ZMod 7) (Fin 2 → ZMod 7)
      (ZMod 7) (AdaptorSig.SchnorrSig (ZMod 7) 7) where
  keyGen := (fun kp => ⟨(kp.pk, false), kp.sk⟩) <$> musigTestMS.keyGen
  keyAgg pks := (musigTestMS.keyAgg (fun i => (pks i).1), false)
  nonceGen := musigTestMS.nonceGen
  partialSign pks R_pub m i r sk := musigTestMS.partialSign (fun j => (pks j).1) R_pub m i r sk
  verifyPartial pks R_pub m i s := musigTestMS.verifyPartial (fun j => (pks j).1) R_pub m i s
  aggregate pks R_pub m s := musigTestMS.aggregate (fun j => (pks j).1) R_pub m s
  verify pk_agg m sig := musigTestMS.verify pk_agg.1 m sig

private noncomputable def musigCommitteeSubAdv :
    MultiSignature.RogueKeyAdversary 2 (ZMod 7 × Bool) (ZMod 7) (Fin 2 → ZMod 7) (ZMod 7)
      (AdaptorSig.SchnorrSig (ZMod 7) 7) := fun pkStar => do
  let r₁ : Fin 2 → ZMod 7 := fun _ => 2
  let otherNonces : Fin 2 → Fin 2 → ZMod 7 := fun _ j => r₁ j • (1 : ZMod 7)
  let pks₁ : Fin 2 → ZMod 7 × Bool := ![pkStar, ((3 : ZMod 7) • (1 : ZMod 7), false)]
  let pks₂ : Fin 2 → ZMod 7 × Bool := ![pkStar, ((3 : ZMod 7) • (1 : ZMod 7), true)]
  match ← ProbOracleComp.query .openSession with
  | .opened sid honestNonce =>
      match ← ProbOracleComp.query (.completeSession sid pks₁ 0 otherNonces (4 : ZMod 7)) with
      | .responded ps₀ =>
          let fullNonces := Function.update otherNonces 0 honestNonce
          let ps₁ := musigIgnoreTagMS.partialSign pks₁ fullNonces 4 1 r₁ 3
          pure (some ⟨pks₂, 0, 4, musigIgnoreTagMS.aggregate pks₁ fullNonces 4 ![ps₀, ps₁]⟩)
      | _ => pure none
  | _ => pure none

private theorem musigCommitteeSub_eval_eq_pure_true :
    ProbComp.eval (musigIgnoreTagMS.rogueKeyEufCmaExperiment musigCommitteeSubAdv) =
      PMF.pure true := by
  simp only [MultiSignature.rogueKeyEufCmaExperiment, ProbComp.eval_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp => ?_
  simp only [musigIgnoreTagMS, ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  obtain ⟨kp₀, hkp₀, rfl⟩ := hkp
  supp_cases hkp₀ [musig2MultiSignature] with ⟨sk₀, rfl⟩
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  simp only [musigCommitteeSubAdv, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    StateT.run_bind, MultiSignature.RogueKeyOracleState.empty] at hout
  supp_cases hout with ⟨r1, hr1, hrest⟩
  supp_cases hr1 [StateT.run, MultiSignature.rogueKeyOracle, musigIgnoreTagMS,
    musig2MultiSignature] with ⟨np, ⟨r₀, rfl⟩, rfl⟩
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind] at hrest
  simp only [StateT.run, MultiSignature.rogueKeyOracle, musigIgnoreTagMS, Matrix.cons_val_zero,
    ↓reduceIte, takeOpenSession_cons_self, pure_bind, ProbOracleComp.runState_pure] at hrest
  rw [show (pure _ : StateT _ ProbComp _) _ = pure (_, _) from rfl] at hrest
  supp_cases hrest with rfl
  have hproj (b : Bool) : (fun i : Fin 2 =>
      (![(sk₀ • (1 : ZMod 7), false), ((3 : ZMod 7) • 1, b)] i).1) =
      ![sk₀ • 1, (3 : ZMod 7) • 1] := funext fun i => by fin_cases i <;> rfl
  have hne : MultiSignature.cosignerMultiset
      ![(sk₀ • (1 : ZMod 7), false), ((3 : ZMod 7) • 1, true)] ≠
      MultiSignature.cosignerMultiset
        ![(sk₀ • (1 : ZMod 7), false), ((3 : ZMod 7) • 1, false)] := fun h => by
    have hmem : ((3 : ZMod 7) • (1 : ZMod 7), true) ∈
        MultiSignature.cosignerMultiset
          ![(sk₀ • (1 : ZMod 7), false), ((3 : ZMod 7) • 1, false)] :=
      h ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨1, rfl⟩)
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
    have h2 := congrArg Prod.snd hi
    fin_cases i <;> cases h2
  simp only [musigIgnoreTagMS, Matrix.cons_val_zero, List.mem_singleton,
    MultiSignature.CosignerMsgPair.ext_iff, hne, false_and, not_false_eq_true, decide_true,
    Bool.true_and, hproj, musigTestMS_verify_two_party sk₀ r₀, ProbComp.eval_pure]

/-- Positive permutation-freshness boundary and negative non-binding `keyAgg` committee-substitution
witness for `MultiSignature.rogueKeyEufCmaExperiment`: permuting cosigners preserves
`cosignerMultiset` (rejecting permuted replays), whereas `musigIgnoreTagMS` satisfies `Correct` and
collides on `keyAgg`, yet `musigCommitteeSubAdv` substitutes cosigner `(3 • 1, true)` after 1
session to achieve exact advantage `= 1` and refute `RogueKeyEUFCMA`. -/
private example :
    musigIgnoreTagMS.Correct ∧
    (∀ pkStar : ZMod 7 × Bool,
      musigIgnoreTagMS.keyAgg ![pkStar, ((3 : ZMod 7) • 1, true)] =
        musigIgnoreTagMS.keyAgg ![pkStar, ((3 : ZMod 7) • 1, false)]) ∧
    (∀ pkStar : ZMod 7,
      (⟨MultiSignature.cosignerMultiset ![(3 : ZMod 7) • 1, pkStar], (4 : ZMod 7)⟩ :
          MultiSignature.CosignerMsgPair (ZMod 7) (ZMod 7)) ∈
        [⟨MultiSignature.cosignerMultiset ![pkStar, (3 : ZMod 7) • 1], 4⟩]) ∧
    Game.advantage (ProbComp.eval (musigIgnoreTagMS.rogueKeyEufCmaExperiment musigCommitteeSubAdv))
      (PMF.pure false) = 1 ∧
    ¬ MultiSignature.RogueKeyEUFCMA (fun _ => musigIgnoreTagMS) (fun _ => True) := by
  have hadv : Game.advantage
      (ProbComp.eval (musigIgnoreTagMS.rogueKeyEufCmaExperiment musigCommitteeSubAdv))
      (PMF.pure false) = 1 := by
    rw [musigCommitteeSub_eval_eq_pure_true, Game.advantage_pure_of_ne (by decide)]
  refine ⟨fun kps hkps nonces hnonces m =>
      musig2MultiSignature_correct (1 : ZMod 7) musigTestHagg musigTestHnon musigTestHsig
        (fun i => ⟨(kps i).pk.1, (kps i).sk⟩)
        (fun i => by
          have hi := hkps i
          simp only [musigIgnoreTagMS, ProbComp.eval_map, PMF.mem_support_map_iff] at hi
          obtain ⟨kp₀, hkp₀, hEq⟩ := hi
          simpa only [← hEq] using hkp₀)
        nonces hnonces m,
    fun pkStar => by
      have hproj : (fun i : Fin 2 => (![pkStar, ((3 : ZMod 7) • 1, true)] i).1) =
          fun i : Fin 2 => (![pkStar, ((3 : ZMod 7) • 1, false)] i).1 :=
        funext fun i => by fin_cases i <;> rfl
      simp only [musigIgnoreTagMS, hproj],
    fun pkStar => by
      have hperm : (![(3 : ZMod 7) • 1, pkStar] : Fin 2 → ZMod 7) =
          ![pkStar, (3 : ZMod 7) • 1] ∘ Equiv.swap 0 1 := funext fun i => by fin_cases i <;> rfl
      rw [hperm, MultiSignature.cosignerMultiset_comp_equiv]
      exact List.mem_singleton_self _,
    hadv,
    fun ⟨_, hind⟩ => not_negligible_const (c := 1) one_ne_zero
      ((hind (fun _ => musigCommitteeSubAdv) trivial).congr fun _ => hadv)⟩

/-- Regression witness for single-index Pi-type vacuity in `MultiSignature.RogueKeyEUFCMA`: for the
asymptotic `naiveMultiSig` family with signer schedule `n κ = κ` (where `n 0 = 0` makes `Fin 0`
empty), abstaining with `none` keeps the dependent adversary family inhabited (positive witness)
and refutes `MultiSignature.RogueKeyEUFCMA` across `κ ≥ 2` (negative witness). -/
private example :
    let MS : (κ : ℕ) → MultiSignature κ (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)
        (AdaptorSig.SchnorrSig (ZMod 7) 7) := fun κ =>
      naiveMultiSig (n := κ) (q := 7) (1 : ZMod 7) musigTestHsig
    (∃ A : (κ : ℕ) → MultiSignature.RogueKeyAdversary κ (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)
      (AdaptorSig.SchnorrSig (ZMod 7) 7), (fun _ => True) A) ∧
    ¬ MultiSignature.RogueKeyEUFCMA MS (fun _ => True) := by
  intro MS
  let A : (κ : ℕ) → MultiSignature.RogueKeyAdversary κ (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)
      (AdaptorSig.SchnorrSig (ZMod 7) 7)
    | 0 => fun _ => pure none
    | 1 => fun _ => pure none
    | m + 2 => naiveRogueKeyAdversary (n := m + 2) (q := 7) (1 : ZMod 7) musigTestHsig 0 1 5 3 4
  refine ⟨⟨A, trivial⟩, fun ⟨_, hind⟩ => ?_⟩
  refine not_negligible_of_eventually_ge (c := 1) one_ne_zero ?_ (hind A trivial)
  refine Filter.eventually_atTop.mpr ⟨2, fun κ hκ => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hκ
  have hne : (0 : Fin (m + 2)) ≠ (1 : Fin (m + 2)) := fun h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one'] at hv
    exact Nat.zero_ne_one hv
  exact le_of_eq (naiveMultiSig_rogueKey_attack_advantage_one (n := m + 2) (q := 7)
    (1 : ZMod 7) musigTestHsig hne 5 3 4).symm

private def frostTestParams : Shamir.Params (ZMod 11) (Fin 3) :=
  Shamir.zmodShamirParams (t := 1) (k := 3) (p := 11) (by decide) (by decide)

private def frostTestSuite : RFC9591HashSuite 11 :=
  RFC9591HashSuite.ofPrefixHash [⟨70, by decide⟩, ⟨82, by decide⟩] id
    (fun bs => (bs.foldl (fun acc b => acc + b.val) 0 : ZMod 11))

private def frostTestToByte (x : ZMod 11) : List Byte :=
  [⟨x.val, Nat.lt_trans x.val_lt (by decide)⟩]

private def frostTestHBind :
    ZMod 11 → Fin 3 → Finset (Fin 3) → (Fin 3 → FROST.CommitPair (ZMod 11)) → ZMod 11 → ZMod 11 :=
  fun pk i _ commits m =>
    frostTestSuite.frostBindingFactor (frostTestToByte pk)
      (frostTestToByte (commits 0).D ++ frostTestToByte (commits 0).E)
      (frostTestToByte m) [⟨i.val + 1, by omega⟩]

private def frostTestHSig : ZMod 11 → ZMod 11 → ZMod 11 → ZMod 11 :=
  fun R pk m =>
    frostTestSuite.frostChallenge (frostTestToByte R) (frostTestToByte pk) (frostTestToByte m)

private noncomputable abbrev frostTestTS :
    ThresholdSignature (Fin 3) (ZMod 11) (ZMod 11) (ZMod 11) (FROST.NoncePair 11)
      (FROST.CommitPair (ZMod 11)) (ZMod 11) (FROST.Sig (ZMod 11) 11) :=
  frostThresholdSignature (q := 11) (G := ZMod 11) (1 : ZMod 11) frostTestParams
    frostTestHBind frostTestHSig

private theorem frostTestTS_threshold : frostTestTS.threshold = 2 := by
  simp only [frostThresholdSignature_threshold, frostTestParams, Shamir.zmodShamirParams]

private theorem frostTestParams_authorized_pair :
    Shamir.authorized frostTestParams ({0, 1} : Finset (Fin 3)) := by
  simp only [Shamir.authorized, frostTestParams]
  decide

/-- Concrete non-vacuity witness for 2-of-3 `ThresholdSignature` (`FROST` over `ZMod 11`) wired
via `frostThresholdSignatureOfSuite`. -/
private example :
    let quorum : Finset (Fin 3) := {0, 1}
    frostTestTS = frostThresholdSignatureOfSuite (q := 11) (G := ZMod 11) (1 : ZMod 11)
      frostTestParams frostTestSuite frostTestToByte
      (fun _ commits => frostTestToByte (commits 0).D ++ frostTestToByte (commits 0).E)
      frostTestToByte (fun i => [⟨i.val + 1, by omega⟩]) ∧
    Pr[frostTestTS.honestExperiment quorum (5 : ZMod 11)] = 1 ∧
    frostTestTS.IdentifiableAbort ∧
    Game.advantage (ProbComp.eval (frostTestTS.tsStaticUfCmaExperimentWithCap 3
      (frostThresholdViolationAdversary (1 : ZMod 11) frostTestParams frostTestHSig quorum 6 5)))
      (PMF.pure false) = 1 ∧
    Game.advantage (ProbComp.eval (frostTestTS.tsStaticUfCmaExperiment
      (frostThresholdViolationAdversary (1 : ZMod 11) frostTestParams frostTestHSig quorum 6 5)))
      (PMF.pure false) = 0 :=
  ⟨rfl,
    frostThresholdSignature_honest_prob_one (1 : ZMod 11) frostTestParams frostTestHBind
      frostTestHSig frostTestParams_authorized_pair 5,
    frostThresholdSignature_identifiableAbort (1 : ZMod 11) frostTestParams frostTestHBind
      frostTestHSig,
    frost_thresholdViolation_forgery_advantage_one (1 : ZMod 11) frostTestParams frostTestHBind
      frostTestHSig frostTestParams_authorized_pair (by decide) 6 5,
    frost_thresholdViolation_rejected_under_strict_guard (1 : ZMod 11) frostTestParams
      frostTestHBind frostTestHSig frostTestParams_authorized_pair 6 5⟩

/-- Positive and negative minimum-quorum aggregation regression witness for 2-of-3 `FROST` over
`ZMod 11` wired via `frostThresholdSignatureOfSuite` (`TS.threshold = 2`, IRTF RFC 9591,
Sections 5 and 5.3): authorized `{0, 1}` aggregates to a verifying signature, while sub-threshold
`∅` and honest singleton `{0}` are rejected with `.insufficientQuorum`. -/
private example :
    let r : Shamir.Randomness frostTestParams := fun _ => 2
    let pk : ZMod 11 := (4 : ZMod 11) • (1 : ZMod 11)
    let vks : Fin 3 → ZMod 11 := fun j => Shamir.share frostTestParams r 4 j • (1 : ZMod 11)
    let np : FROST.NoncePair 11 := ⟨1, 1⟩
    let commits : Fin 3 → FROST.CommitPair (ZMod 11) := fun _ => FROST.commitNonces (1 : ZMod 11) np
    let shares2 : Fin 3 → ZMod 11 := fun j =>
      frostTestTS.partialSign pk {0, 1} commits 6 j np (Shamir.share frostTestParams r 4 j)
    let shares1 : Fin 3 → ZMod 11 := fun j =>
      frostTestTS.partialSign pk {0} commits 6 j np (Shamir.share frostTestParams r 4 j)
    frostTestTS.threshold = 2 ∧
    (∀ i ∈ ({0, 1} : Finset (Fin 3)),
      frostTestTS.verifyShare pk {0, 1} commits 6 i (vks i) (shares2 i) = true) ∧
    (∃ sig, frostTestTS.aggregate pk {0, 1} commits vks 6 shares2 = .signature sig ∧
      frostTestTS.verify pk 6 sig = true) ∧
    frostTestTS.aggregate pk ∅ commits vks 6 shares1 = .insufficientQuorum ∧
    (∀ sig, frostTestTS.aggregate pk ∅ commits vks 6 shares1 ≠ .signature sig) ∧
    frostTestTS.verify pk 6 ⟨0, 0⟩ = false ∧
    frostTestTS.verifyShare pk {0} commits 6 0 (vks 0) (shares1 0) = true ∧
    frostTestTS.aggregate pk {0} commits vks 6 shares1 = .insufficientQuorum ∧
    (∀ sig, frostTestTS.aggregate pk {0} commits vks 6 shares1 ≠ .signature sig) := by
  intro r pk vks np commits shares2 shares1
  have hq2 : frostTestParams.threshold + 1 ≤ ({0, 1} : Finset (Fin 3)).card :=
    frostTestParams_authorized_pair
  set ρ2 : Fin 3 → ZMod 11 := fun j => frostTestHBind pk j {0, 1} commits 6
  set R2 : ZMod 11 := FROST.groupCommit {0, 1} commits ρ2
  have hver2 : ∀ i ∈ ({0, 1} : Finset (Fin 3)),
      FROST.verifyShare (1 : ZMod 11) (commits i) (ρ2 i)
        (FROST.shamirWeight frostTestParams {0, 1} i)
        (frostTestHSig R2 pk 6) (vks i) (shares2 i) := fun _ _ =>
    FROST.verifyShare_partialSign (1 : ZMod 11) np _ _ _ _
  have hnotBad2 : ¬ (frostBadShares (1 : ZMod 11) frostTestParams frostTestHBind frostTestHSig
      pk {0, 1} commits vks 6 shares2).Nonempty := by
    rintro ⟨j, hj⟩
    rw [mem_frostBadShares_iff] at hj
    exact hj.2 (hver2 j hj.1)
  have hagg0 : frostTestTS.aggregate pk ∅ commits vks 6 shares1 = .insufficientQuorum :=
    (frostThresholdSignature_aggregate_eq_insufficientQuorum_iff ..).mpr
      (by
        simp only [frostTestParams]
        decide)
  have hagg1 : frostTestTS.aggregate pk {0} commits vks 6 shares1 = .insufficientQuorum :=
    (frostThresholdSignature_aggregate_eq_insufficientQuorum_iff ..).mpr
      (by
        simp only [frostTestParams]
        decide)
  refine ⟨frostTestTS_threshold,
    (fun i hi => by
      simp only [frostThresholdSignature, decide_eq_true_eq]
      exact hver2 i hi),
    ⟨FROST.aggregate {0, 1} R2 shares2,
      by simp only [frostThresholdSignature, hq2, ↓reduceIte]
         exact ite_eq_right_iff.mpr fun h => absurd h hnotBad2,
      by simp only [frostThresholdSignature_verify, decide_eq_true_eq]
         exact FROST.verify_aggregate_of_verifyShare (1 : ZMod 11) _ pk 6 {0, 1} commits ρ2 _ _ vks
           (FROST.sum_shamirWeight_smul_vk frostTestParams r 4 frostTestParams_authorized_pair
             (1 : ZMod 11)) hver2⟩,
    hagg0, (fun _ h => by cases hagg0.symm.trans h),
    by simp only [frostThresholdSignature_verify, FROST.verify, frostTestHSig, frostTestSuite,
         frostTestToByte, pk]
       decide,
    by simp only [frostThresholdSignature, decide_eq_true_eq, commits, vks, shares1]
       exact FROST.verifyShare_partialSign (1 : ZMod 11) np _ _ _ _,
    hagg1, (fun _ h => by cases hagg1.symm.trans h)⟩

private noncomputable def frostFramingTS :
    ThresholdSignature (Fin 3) (ZMod 11) (ZMod 11) (ZMod 11) (FROST.NoncePair 11)
      (FROST.CommitPair (ZMod 11) × Bool) (ZMod 11) (FROST.Sig (ZMod 11) 11) where
  threshold := frostTestTS.threshold
  keyGen := frostTestTS.keyGen
  commitGen := do let np ← frostTestTS.commitGen; return ⟨np.sec, (np.pub, false)⟩
  partialSign pk q cs m i nsec sk := frostTestTS.partialSign pk q (fun j => (cs j).1) m i nsec sk
  verifyShare pk q cs m i vk sh :=
    decide (i = 0 ∨ ∀ j ∈ q, (cs j).2 = false) &&
      frostTestTS.verifyShare pk q (fun j => (cs j).1) m i vk sh
  aggregate pk q cs vks m shs :=
    if frostTestTS.threshold ≤ q.card then
      let bad := q.filter fun j =>
        !(decide (j = 0 ∨ ∀ k ∈ q, (cs k).2 = false) &&
          frostTestTS.verifyShare pk q (fun k => (cs k).1) m j (vks j) (shs j))
      if bad.Nonempty then .blame bad
      else frostTestTS.aggregate pk q (fun k => (cs k).1) vks m shs
    else .insufficientQuorum
  verify := frostTestTS.verify

/-- Positive non-framing witness for `ThresholdSignature.IdentifiableAbort`: when corrupt party `0`
submits an arbitrary commitment `⟨7, 9⟩` and forged share `0` while honest party `1` runs
`commitGen` and `partialSign` honestly on quorum `{0, 1}`,
`IdentifiableAbort.not_mem_blame_of_honest` excludes honest party `1` from `.blame`, and a concrete
supported `(keys, np)` instance reaches `.blame {0}`. -/
private example :
    (∀ keys ∈ (ProbComp.eval frostTestTS.keyGen).support,
      ∀ np ∈ (ProbComp.eval frostTestTS.commitGen).support,
        let quorum : Finset (Fin 3) := {0, 1}
        let commits : Fin 3 → FROST.CommitPair (ZMod 11) :=
          fun j => if j = 1 then np.pub else ⟨7, 9⟩
        let shares : Fin 3 → ZMod 11 := fun j =>
          if j = 1 then
            frostTestTS.partialSign keys.groupPk quorum commits 5 1 np.sec (keys.secShares 1)
          else 0
        ∀ culprits,
          frostTestTS.aggregate keys.groupPk quorum commits keys.verShares 5 shares =
            .blame culprits → (1 : Fin 3) ∉ culprits) ∧
    (∃ keys ∈ (ProbComp.eval frostTestTS.keyGen).support,
      ∃ np ∈ (ProbComp.eval frostTestTS.commitGen).support,
        let quorum : Finset (Fin 3) := {0, 1}
        let commits : Fin 3 → FROST.CommitPair (ZMod 11) :=
          fun j => if j = 1 then np.pub else ⟨7, 9⟩
        let shares : Fin 3 → ZMod 11 := fun j =>
          if j = 1 then
            frostTestTS.partialSign keys.groupPk quorum commits 5 1 np.sec (keys.secShares 1)
          else 0
        frostTestTS.aggregate keys.groupPk quorum commits keys.verShares 5 shares =
          .blame {0}) := by
  refine ⟨fun _ hkeys _ hnp _ hblame =>
      (frostThresholdSignature_identifiableAbort (1 : ZMod 11) frostTestParams frostTestHBind
        frostTestHSig).not_mem_blame_of_honest hkeys hnp rfl rfl hblame, ?_⟩
  let r : Shamir.Randomness frostTestParams := 0
  let keys : ThresholdKeys (Fin 3) (ZMod 11) (ZMod 11) :=
    ⟨(0 : ZMod 11) • (1 : ZMod 11),
      fun i => Shamir.share frostTestParams r 0 i • (1 : ZMod 11),
      fun i => Shamir.share frostTestParams r 0 i⟩
  let npSec : FROST.NoncePair 11 := ⟨1, 1⟩
  let np : NoncePairOut (FROST.NoncePair 11) (FROST.CommitPair (ZMod 11)) :=
    ⟨npSec, FROST.commitNonces (1 : ZMod 11) npSec⟩
  have hkeys : keys ∈ (ProbComp.eval frostTestTS.keyGen).support := by
    simp only [frostThresholdSignature, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype,
      PMF.mem_support_pure_iff, true_and]
    exact ⟨0, r, rfl⟩
  have hnp : np ∈ (ProbComp.eval frostTestTS.commitGen).support := by
    simp only [frostThresholdSignature, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype,
      PMF.mem_support_pure_iff, true_and]
    exact ⟨npSec, rfl⟩
  refine ⟨keys, hkeys, np, hnp, ?_⟩
  refine (frostThresholdSignature_singleFault_blame (1 : ZMod 11) frostTestParams frostTestHBind
    frostTestHSig hkeys frostTestParams_authorized_pair
    (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset _)) _ 5 _ (fun i hi hne => ?_) ?_).1
  · have hi1 : i = 1 := by
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi :
        i = 0 ∨ i = 1) with rfl | rfl
      · exact absurd rfl hne
      · rfl
    subst hi1
    simp only [frostThresholdSignature, ↓reduceIte, decide_eq_true_eq, keys, np]
    exact FROST.verifyShare_partialSign (1 : ZMod 11) npSec _ _ _ _
  · simp only [frostThresholdSignature, decide_eq_false_iff_not, FROST.verifyShare, keys, r,
      Shamir.share_zero, zero_smul, smul_zero, add_zero, FROST.boundCommit, frostTestHBind,
      frostTestSuite, frostTestToByte]
    decide

/-- Negative framing witness for `ThresholdSignature.IdentifiableAbort`: `frostFramingTS` satisfies
`Correct`, yet fails `IdentifiableAbort` because a single corrupt peer setting `.2 = true` causes
`verifyShare` to reject honest party `1`. -/
private example : frostFramingTS.Correct ∧ ¬ frostFramingTS.IdentifiableAbort := by
  refine ⟨?_, ?_⟩
  · intro keys hkeys quorum hq m nonces hnonces
    have hfalse : ∀ j ∈ quorum, (nonces j).pub.2 = false := fun j hj => by
      have hnj := hnonces j hj
      supp_cases hnj [frostFramingTS] with ⟨np₀, _, hEq⟩
      rw [hEq]
    have hbase : ∀ i ∈ quorum,
        ⟨(nonces i).sec, (nonces i).pub.1⟩ ∈ (ProbComp.eval frostTestTS.commitGen).support :=
      fun i hi => by
        have hni := hnonces i hi
        supp_cases hni [frostFramingTS] with ⟨np₀, hnp₀, hEq⟩
        simpa only [hEq] using hnp₀
    obtain ⟨hver, sig, hagg, hsig⟩ := frostThresholdSignature_correct (1 : ZMod 11) frostTestParams
      frostTestHBind frostTestHSig keys hkeys quorum hq m
      (fun i => ⟨(nonces i).sec, (nonces i).pub.1⟩) hbase
    have hdec : ∀ i : Fin 3, decide (i = 0 ∨ ∀ j ∈ quorum, (nonces j).pub.2 = false) = true :=
      fun _ => decide_eq_true (Or.inr hfalse)
    have hnotBad : ¬ (quorum.filter fun j =>
        !(decide (j = 0 ∨ ∀ k ∈ quorum, (nonces k).pub.2 = false) &&
          frostTestTS.verifyShare keys.groupPk quorum (fun k => (nonces k).pub.1) m j
            (keys.verShares j) (frostTestTS.partialSign keys.groupPk quorum
              (fun k => (nonces k).pub.1) m j (nonces j).sec (keys.secShares j)))).Nonempty := by
      rintro ⟨j, hj⟩
      simp only [Finset.mem_filter, hdec, Bool.true_and, hver j (Finset.mem_filter.mp hj).1,
        Bool.not_true, Bool.false_eq_true, and_false] at hj
    have hq' : frostTestTS.threshold ≤ quorum.card := hq
    refine ⟨fun i hi => by simp only [frostFramingTS, hdec, Bool.true_and, hver i hi], sig, ?_,
      hsig⟩
    simp only [frostFramingTS, hq', ↓reduceIte]
    exact (ite_eq_right_iff.mpr fun h => absurd h hnotBad).trans hagg
  · intro hia
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval frostFramingTS.keyGen).support_nonempty
    obtain ⟨np, hnp⟩ := (ProbComp.eval frostFramingTS.commitGen).support_nonempty
    have hnp2 : np.pub.2 = false := by
      supp_cases hnp [frostFramingTS] with ⟨np₀, _, hEq⟩
      rw [hEq]
    let cs : Fin 3 → FROST.CommitPair (ZMod 11) × Bool := fun j => (np.pub.1, decide (j = 0))
    have hcomm : cs 1 = np.pub := Prod.ext rfl (by
      simp only [cs, hnp2]
      decide)
    have htrue := (hia keys hkeys ({0, 1} : Finset (Fin 3)) cs 0 (fun _ => 0)).2.2.2.2
      frostTestParams_authorized_pair 1 (by decide) np hnp hcomm
    have hfalse : decide ((1 : Fin 3) = 0 ∨ ∀ j ∈ ({0, 1} : Finset (Fin 3)), (cs j).2 = false) =
        false := decide_eq_false (not_or.mpr ⟨by decide, fun hall => by cases hall 0 (by decide)⟩)
    simp only [frostFramingTS, hfalse, Bool.false_and, Bool.false_eq_true] at htrue

private noncomputable def frostInteractiveForger :
    ThresholdSignature.StaticForger (Fin 3) (ZMod 11) (ZMod 11) (ZMod 11)
      (FROST.CommitPair (ZMod 11)) (ZMod 11) (FROST.Sig (ZMod 11) 11) Unit where
  corruptChoose := pure ⟨{2}, ()⟩
  forge _ groupPk vks _ := do
    let quorum : Finset (Fin 3) := {0, 1}
    let rBad ← ProbOracleComp.query (.openPartySession 2)
    let r₀ ← ProbOracleComp.query (.openPartySession 0)
    let r₁ ← ProbOracleComp.query (.openPartySession 1)
    match rBad, r₀, r₁ with
    | .rejected, .opened sid₀ c₀, .opened sid₁ c₁ =>
        let cs : Fin 3 → FROST.CommitPair (ZMod 11) := fun i =>
          if i = 0 then c₀ else if i = 1 then c₁ else ⟨0, 0⟩
        let sWrong ← ProbOracleComp.query (.completePartySession 0 sid₁ quorum 5 cs)
        let s₀ ← ProbOracleComp.query (.completePartySession 0 sid₀ quorum 5 cs)
        let sReplay ← ProbOracleComp.query (.completePartySession 0 sid₀ quorum 5 cs)
        let s₁ ← ProbOracleComp.query (.completePartySession 1 sid₁ quorum 5 cs)
        match sWrong, s₀, sReplay, s₁ with
        | .rejected, .responded sh₀, .rejected, .responded sh₁ =>
            match frostTestTS.aggregate groupPk quorum cs vks 5
                (fun i => if i = 0 then sh₀ else sh₁) with
            | .signature sig => pure (some ⟨(5 : ZMod 11), sig⟩)
            | .blame _ | .insufficientQuorum => pure none
        | _, _, _, _ => pure none
    | _, _, _ => pure none

/-- Interactive per-party session trace for `frostInteractiveForger` under
`ThresholdSignature.tsSignOracle` (2-of-3 `FROST` over `ZMod 11`): rejects corrupt-party
`.openPartySession 2`, rejects wrong-party `.completePartySession 0 sid₁` without consuming `sid₁`,
completes honest signers `0` and `1` individually, rejects replayed `sid₀`, and aggregates to a
verifying signature with `openSessions = []` and `fg.msg ∈ out.2.queriedMsgs`. -/
private theorem frostInteractiveForger_run (keys : ThresholdKeys (Fin 3) (ZMod 11) (ZMod 11))
    (hkeys : keys ∈ (ProbComp.eval frostTestTS.keyGen).support)
    {out : Option (MsgSigPair (ZMod 11) (FROST.Sig (ZMod 11) 11)) ×
      ThresholdSignature.TSOracleState (Fin 3) (ZMod 11) (FROST.NoncePair 11)
        (FROST.CommitPair (ZMod 11))}
    (hout : out ∈ (ProbComp.eval (((frostInteractiveForger.forge () keys.groupPk keys.verShares
      (Threshold.Signature.corruptKeys ({2} : Finset (Fin 3)) keys.secShares)).runState
        (frostTestTS.tsSignOracle {2} keys)).run
          (ThresholdSignature.TSOracleState.empty ..))).support) :
    ∃ fg, out.1 = some fg ∧ frostTestTS.verify keys.groupPk fg.msg fg.sig = true ∧
      out.2.openSessions = [] ∧ fg.msg ∈ out.2.queriedMsgs := by
  have hia := frostThresholdSignature_identifiableAbort (1 : ZMod 11) frostTestParams
    frostTestHBind frostTestHSig
  have hauth : frostTestTS.threshold ≤ ({0, 1} : Finset (Fin 3)).card :=
    frostTestTS_threshold.symm ▸ (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card)
  simp only [frostInteractiveForger, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    StateT.run_bind, ThresholdSignature.TSOracleState.empty] at hout
  supp_cases hout with ⟨rB, hrB, hr0⟩
  simp only [StateT.run, ThresholdSignature.tsSignOracle, show (2 : Fin 3) ∈ ({2} : Finset (Fin 3))
    by decide, not_true_eq_false, ↓reduceIte] at hrB
  supp_cases hrB with rfl
  obtain ⟨r0, hr0', hr1⟩ := hr0
  have h0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  simp only [StateT.run, ThresholdSignature.tsSignOracle, h0, not_false_eq_true, ↓reduceIte] at hr0'
  supp_cases hr0' with ⟨np0, hnp0, rfl⟩
  obtain ⟨r1, hr1', hrest⟩ := hr1
  have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  simp only [StateT.run, ThresholdSignature.tsSignOracle, h1, not_false_eq_true, ↓reduceIte] at hr1'
  supp_cases hr1' with ⟨np1, hnp1, rfl⟩
  set cs : Fin 3 → FROST.CommitPair (ZMod 11) := fun i =>
    if i = 0 then np0.pub else if i = 1 then np1.pub else ⟨0, 0⟩
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind] at hrest
  simp only [StateT.run, ThresholdSignature.tsSignOracle, h0, h1, hauth, Nat.zero_add,
    show (1 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide,
    show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide, takeOpenSession_cons_self,
    takeOpenSession_cons_ne Nat.one_ne_zero, takeOpenSession_nil, Option.map_some, Option.map_none,
    ↓reduceIte, not_false_eq_true, and_self, false_and, pure_bind] at hrest
  set shs : Fin 3 → ZMod 11 := fun i =>
    if i = 0 then frostTestTS.partialSign keys.groupPk {0, 1} cs 5 0 np0.sec (keys.secShares 0)
    else frostTestTS.partialSign keys.groupPk {0, 1} cs 5 1 np1.sec (keys.secShares 1)
  cases hagg : frostTestTS.aggregate keys.groupPk {0, 1} cs keys.verShares 5 shs with
  | insufficientQuorum =>
    exact absurd ((hia keys hkeys {0, 1} cs 5 shs).1.mp hagg) (Nat.not_lt.mpr hauth)
  | blame culprits =>
    obtain ⟨_, ⟨j, hj⟩, hsub, _⟩ := (hia keys hkeys {0, 1} cs 5 shs).2.1 culprits hagg
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hj :
        j = 0 ∨ j = 1) with rfl | rfl
    · exact absurd hj (hia.not_mem_blame_of_honest hkeys hnp0 rfl rfl hagg)
    · exact absurd hj (hia.not_mem_blame_of_honest hkeys hnp1 rfl rfl hagg)
  | signature sig =>
    dsimp only [cs, shs] at hagg
    rw [hagg] at hrest
    simp only [ProbOracleComp.runState_pure] at hrest
    rw [show (pure _ : StateT _ ProbComp _) _ = pure (_, _) from rfl] at hrest
    supp_cases hrest with rfl
    exact ⟨_, rfl, ((hia keys hkeys {0, 1} cs 5 shs).2.2.2.1 sig hagg).2, rfl, List.mem_cons_self⟩

/-- Interactive per-party boundary witness for `ThresholdSignature.tsSignOracle`: because
`frostInteractiveForger_run` records `fg.msg ∈ out.2.queriedMsgs`, `frostInteractiveForger` achieves
exact advantage `= 0` in `tsStaticUfCmaExperiment`. -/
private example :
    Game.advantage (ProbComp.eval (frostTestTS.tsStaticUfCmaExperiment frostInteractiveForger))
      (PMF.pure false) = 0 := by
  rw [show ProbComp.eval (frostTestTS.tsStaticUfCmaExperiment frostInteractiveForger) =
      PMF.pure false from by
    simp only [ThresholdSignature.tsStaticUfCmaExperiment,
      ThresholdSignature.tsStaticUfCmaExperimentWithCap, frostInteractiveForger, pure_bind,
      ProbComp.eval_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    obtain ⟨fg, hEq, _, _, hq⟩ := frostInteractiveForger_run keys hkeys hout
    simp only [hEq, hq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and,
      ProbComp.eval_pure], Game.advantage_self]

private noncomputable def frostTaggedLeakTS :
    ThresholdSignature (Fin 3) (ZMod 11) (ZMod 11) (ZMod 11) (FROST.NoncePair 11)
      (FROST.CommitPair (ZMod 11) × Bool) (ZMod 11 × Option (ZMod 11))
      (FROST.Sig (ZMod 11) 11) where
  threshold := frostTestTS.threshold
  keyGen := frostTestTS.keyGen
  commitGen := do let np ← frostTestTS.commitGen; return ⟨np.sec, (np.pub, false)⟩
  partialSign pk q cs m i nsec sk :=
    (frostTestTS.partialSign pk q (fun j => (cs j).1) m i nsec sk,
      if 2 ≤ (q.filter fun j => j ≠ i ∧ (cs j).2 = true).card then some sk else none)
  verifyShare pk q cs m i vk sh := frostTestTS.verifyShare pk q (fun j => (cs j).1) m i vk sh.1
  aggregate pk q cs vks m shs :=
    frostTestTS.aggregate pk q (fun j => (cs j).1) vks m (fun j => (shs j).1)
  verify := frostTestTS.verify

private noncomputable def frostTaggedLeakForger :
    ThresholdSignature.StaticForger (Fin 3) (ZMod 11) (ZMod 11) (ZMod 11)
      (FROST.CommitPair (ZMod 11) × Bool) (ZMod 11 × Option (ZMod 11))
      (FROST.Sig (ZMod 11) 11) Unit where
  corruptChoose := pure ⟨∅, ()⟩
  forge _ groupPk _ _ := do
    let r₀ ← ProbOracleComp.query (.openPartySession 0)
    let r₁ ← ProbOracleComp.query (.openPartySession 1)
    match r₀, r₁ with
    | .opened sid₀ c₀, .opened sid₁ c₁ =>
        let cs₀ : Fin 3 → FROST.CommitPair (ZMod 11) × Bool :=
          fun j => if j = 0 then c₀ else (⟨0, 0⟩, true)
        let cs₁ : Fin 3 → FROST.CommitPair (ZMod 11) × Bool :=
          fun j => if j = 1 then c₁ else (⟨0, 0⟩, true)
        let s₀ ← ProbOracleComp.query (.completePartySession 0 sid₀ Finset.univ (5 : ZMod 11) cs₀)
        let s₁ ← ProbOracleComp.query (.completePartySession 1 sid₁ Finset.univ (5 : ZMod 11) cs₁)
        match s₀, s₁ with
        | .responded (_, some sk₀), .responded (_, some sk₁) =>
            let sk := Shamir.reconstruct frostTestParams ({0, 1} : Finset (Fin 3))
              (fun i => if i.val = 0 then sk₀ else sk₁)
            let R : ZMod 11 := (3 : ZMod 11) • (1 : ZMod 11)
            pure (some ⟨(6 : ZMod 11), ⟨R, 3 + frostTestHSig R groupPk 6 * sk⟩⟩)
        | _, _ => pure none
    | _, _ => pure none

/-- `frostTaggedLeakTS` preserves both `Correct` and `IdentifiableAbort`. -/
private example : frostTaggedLeakTS.Correct ∧ frostTaggedLeakTS.IdentifiableAbort := by
  refine ⟨fun keys hkeys quorum hq m nonces hnonces =>
    frostThresholdSignature_correct (1 : ZMod 11) frostTestParams frostTestHBind frostTestHSig
      keys hkeys quorum hq m (fun i => ⟨(nonces i).sec, (nonces i).pub.1⟩) fun i hi => by
        have hni := hnonces i hi
        supp_cases hni [frostTaggedLeakTS] with ⟨np₀, hnp₀, hEq⟩
        simpa only [hEq] using hnp₀,
    fun keys hkeys quorum commits m shares => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := frostThresholdSignature_identifiableAbort (1 : ZMod 11)
        frostTestParams frostTestHBind frostTestHSig keys hkeys quorum (fun j => (commits j).1) m
        (fun j => (shares j).1)
      refine ⟨h1, h2, h3, h4, fun hq i hi np hnp hcomm => ?_⟩
      supp_cases hnp [frostTaggedLeakTS] with ⟨np₀, hnp₀, rfl⟩
      exact h5 hq i hi np₀ hnp₀ (congrArg Prod.fst hcomm)⟩

private theorem frostTaggedLeak_eval_eq_pure_true :
    ProbComp.eval (frostTaggedLeakTS.tsStaticUfCmaExperiment frostTaggedLeakForger) =
      PMF.pure true := by
  have hcard : ∀ (i : Fin 3) (c : FROST.CommitPair (ZMod 11) × Bool),
      2 ≤ (Finset.univ.filter fun j : Fin 3 =>
        j ≠ i ∧ (if j = i then c else (⟨0, 0⟩, true)).2 = true).card := fun i c => by
    have hEq : (Finset.univ.filter fun j : Fin 3 =>
        j ≠ i ∧ (if j = i then c else (⟨0, 0⟩, true)).2 = true) = Finset.univ.erase i := by
      ext j
      by_cases hji : j = i <;> simp [hji]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp only [ThresholdSignature.tsStaticUfCmaExperiment,
    ThresholdSignature.tsStaticUfCmaExperimentWithCap, frostTaggedLeakForger, pure_bind,
    ProbComp.eval_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  obtain ⟨sk, r, rfl⟩ := mem_support_frostKeyGen (1 : ZMod 11) frostTestParams frostTestHBind
    frostTestHSig hkeys
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind,
    ThresholdSignature.TSOracleState.empty] at hout
  supp_cases hout with ⟨r0, hr0, hr1⟩
  simp only [StateT.run, ThresholdSignature.tsSignOracle, Finset.notMem_empty, not_false_eq_true,
    ↓reduceIte] at hr0
  supp_cases hr0 with ⟨np0, _, rfl⟩
  obtain ⟨r1, hr1', hrest⟩ := hr1
  simp only [StateT.run, ThresholdSignature.tsSignOracle, Finset.notMem_empty, not_false_eq_true,
    ↓reduceIte] at hr1'
  supp_cases hr1' with ⟨np1, _, rfl⟩
  have huniv : frostTestTS.threshold ≤ (Finset.univ : Finset (Fin 3)).card :=
    frostTestTS_threshold.symm ▸ (by decide : 2 ≤ (Finset.univ : Finset (Fin 3)).card)
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind] at hrest
  simp only [StateT.run, ThresholdSignature.tsSignOracle, Finset.notMem_empty, Finset.mem_univ,
    frostTaggedLeakTS, huniv, Nat.zero_add, takeOpenSession_cons_ne Nat.one_ne_zero,
    takeOpenSession_cons_self, Option.map_some, ↓reduceIte, not_false_eq_true, and_self, hcard,
    pure_bind, ProbOracleComp.runState_pure] at hrest
  rw [show (pure _ : StateT _ ProbComp _) _ = pure (_, _) from rfl] at hrest
  supp_cases hrest with rfl
  have hfun : (fun i : ({0, 1} : Finset (Fin 3)) => if i.val = 0 then
      Shamir.share frostTestParams r sk 0 else Shamir.share frostTestParams r sk 1) =
      fun i : ({0, 1} : Finset (Fin 3)) => Shamir.share frostTestParams r sk i.val :=
    funext fun ⟨i, hi⟩ => by
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi :
        i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  have hrecon := hfun.symm ▸ Shamir.reconstruct_share_eq_secret frostTestParams r sk
    frostTestParams_authorized_pair
  have hver : FROST.verify (1 : ZMod 11) frostTestHSig (sk • 1) 6
      ⟨(3 : ZMod 11) • 1, 3 + frostTestHSig ((3 : ZMod 11) • 1) (sk • 1) 6 * sk⟩ := by
    simp only [FROST.verify, add_smul, mul_smul]
  have hlt : (0 : ℕ) < frostTestTS.threshold := frostTestTS_threshold.symm ▸ (by decide : 0 < 2)
  have hnotmem : (6 : ZMod 11) ∉ ([5, 5] : List (ZMod 11)) := by decide
  simp only [hrecon, frostTaggedLeakTS, frostThresholdSignature_verify, Finset.card_empty, hlt,
    hnotmem, not_false_eq_true, decide_true, Bool.and_true, hver, ProbComp.eval_pure]

/-- **Checked negative witness for per-party untrusted-coordinator `tsSignOracle` (exact advantage
= 1 with `corrupt = ∅`)**: under the per-party untrusted-coordinator oracle, `frostTaggedLeakForger`
substitutes flagged commitments into honest cosigner slots with `corrupt = ∅`, extracts `sk₀, sk₁`,
forges on unqueried message `6` with advantage `= 1`, and refutes `StaticTSUFCMA`. -/
private example :
    Game.advantage (ProbComp.eval (frostTaggedLeakTS.tsStaticUfCmaExperiment frostTaggedLeakForger))
      (PMF.pure false) = 1 ∧
    ¬ ThresholdSignature.StaticTSUFCMA (fun _ => frostTaggedLeakTS) (fun _ => True) := by
  have hadv : Game.advantage
      (ProbComp.eval (frostTaggedLeakTS.tsStaticUfCmaExperiment frostTaggedLeakForger))
      (PMF.pure false) = 1 := by
    rw [frostTaggedLeak_eval_eq_pure_true, Game.advantage_pure_of_ne (by decide)]
  exact ⟨hadv, fun ⟨_, hind⟩ => not_negligible_const (c := 1) one_ne_zero
    ((hind (fun _ => frostTaggedLeakForger) trivial).congr fun _ => hadv)⟩

end NonVacuityWitnesses

end Cslib.Crypto.Protocols.Signatures
