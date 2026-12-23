/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
public import CslibFrontier.Crypto.Protocols.Threshold.ThresholdECDSA.MtA
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold ECDSA: Fixed-Instance GG20/CGGMP Signing, Rerandomization, Proactive Refresh, and Reuse

This module formalizes fixed-instance algebraic and exact-`PMF` steps toward the threshold ECDSA
signing pipeline of GG20 ([GennaroGoldfeder2020]) and CGGMP21
([CanettiGennaroGoldfederMakriyannisPeled2021]), presignature rerandomization and single-draw
non-malleability ([GrothShoup2022]; [CanettiGennaroGoldfederMakriyannisPeled2021]), two-epoch
additive proactive share refreshing against mobile adversaries ([HerzbergJareckiKrawczykYung1995];
[CanettiGennaroGoldfederMakriyannisPeled2021]), and the presignature-reuse key-recovery attack
(remaining computational, ZK, and interactive milestones tracked in `#18284`). It builds on
`ecdsaPublicKey`, `ecdsaSign`, `ecdsaVerify` from
`CslibFrontier/Crypto/Protocols/Threshold/LindellECDSA.lean` ([JohnsonMenezesVanstone2001]) and
the pairwise `MtA` / committee multiplication layer in
`CslibFrontier/Crypto/Protocols/Threshold/ThresholdECDSA/MtA.lean`.

## Protocol components and results

1. **GG20 / CGGMP21 Presigning and Online Signing (`PresignSecrets`, `PresignMtATranscript`,
   `PresignPublicData`, `Presignature`, `presignBuild`, `onlinePartialSign`, `onlineAggregate`,
   `thresholdECDSASign`):**
   - Committee `S` holds additive key shares `x_i` (`∑ x_i = x`), additive inverse-nonce shares
     `k_i` (`∑ k_i = k ≠ 0`), and additive masking shares `γ_i` (`∑ γ_i = γ ≠ 0`).
   - Pairwise `MtA` computes additive shares `δ_i` of `k * γ` and `σ_i` of `k * x`, revealing
     `δ = ∑ δ_i = k * γ` and `Γ = ∑ (γ_i • g) = γ • g`, giving `R = δ⁻¹ • Γ = k⁻¹ • g` and
     `r = rx R`.
   - Online signing outputs `s_i = k_i * m' + r * σ_i`, aggregating to `s = k * (m' + r * x)`.
   - `thresholdECDSASign_eq_ecdsaSign` and `thresholdECDSASign_correct` prove exact equality with
     single-party `ecdsaSign` and verification under `ecdsaVerify`, with
     `thresholdECDSASign_shamir_correct` initializing directly from Shamir shares via
     `shamirToAdditive`.
2. **Presigning Rerandomization, Uniform-Shift Bounds & Naive Malleability Witness:**
   - *Additive rerandomization* (`RerandPresignature`, `rerandPresignSign`,
     `rerandPresignSign_correct`; algebraic threshold realization inspired by [GrothShoup2022] via
     the Bar-Ilan–Beaver online inversion trick on `u * γ` and `γ * x`): shifting `R' = R + τ • g`
     with `δ'_i = δ_i + τ * γ_i` and `s_i = δ'⁻¹ * (γ_i * m' + r' * w_i)` verifies under
     `ecdsaVerify` with no extra `MtA` rounds. *Multiplicative rerandomization*
     (`rerandGG20Presign`, `rerandGG20Sign_correct`) shifts `R' = τ⁻¹ • R` directly on GG20
     presignatures.
   - *Uniform-shift rerandomization target-hitting bounds* (single-draw exact-`PMF` steps after
     [GrothShoup2022], tracked in `#18284`; `rerandTargetGame`, `rerandRxTargetGame`,
     `advantage_rerandTargetGame_le`, `advantage_rerandRxTargetGame_le`): for a single fresh
     uniform shift `τ ← U(ZMod q)` with `g ≠ 0`, hitting any fixed target set `T : Finset G` has
     `Game.advantage ≤ T.card / q`, and hitting any fixed target `rTarget : ZMod q` whose fiber
     `{a : ZMod q | rx (a • g) = rTarget}` has size `≤ k` has `Game.advantage ≤ k / q` (capturing
     `x mod q` wraparound on `E(𝔽_p)` curves such as `k = 4` when `q < p < 2q`, and `rx 0`
     totalization).
   - *Naive-presignature malleability witness* (`naivePresigMalleabilityGame`,
     `naiveGammaShiftOpening`, `naiveDeltaShiftOpening`,
     `advantage_naiveGammaShiftMalleability_eq_one`,
     `advantage_naiveDeltaShiftMalleability_eq_one`): omitting round-1/round-2 consistency checks
     lets a rushing adversary controlling a single party `a ∈ S` shift `Γ_a` or `δ_a` (for
     `∑ δ_i ≠ 0`) to force an arbitrary target nonce point `R_target` (or arbitrary nonzero scalar
     multiple `c • R_hon`) with `Game.advantage = 1`.
3. **Proactive Share Refresh Security Game (`proactiveRefresh`, `MobileAdvView`,
   `proactiveRefreshSimView`, `proactiveRefreshGame`, `corruptDealerRecoverSk`,
   `staleRefreshGame`, `staleRefreshKeyRecoveryGame`):**
   - Formalizes `n`-of-`n` additive zero-sharing proactive refresh (as in
     [CanettiGennaroGoldfederMakriyannisPeled2021], motivated by
     [HerzbergJareckiKrawczykYung1995]) with static `zOther`: each party `i ∈ S` deals zero-shares
     `z_{i,j}` summing to `0`, updating `x'_j = x_j + ∑ i ∈ S, z_{i,j}` while preserving the secret
     key (`sum_proactiveRefresh`).
   - `MobileAdvView` captures epoch-1 shares `epoch1Shares` on `C₁`, transition-phase refresh
     messages `refreshMsgs` received by `C₁ ∩ C₂`, optional full dealer leakage
     `corruptDealerLeak` when `hRef ∈ C₁ ∩ C₂`, and epoch-2 shares `epoch2Shares` on `C₂`.
   - For ANY mobile adversary corrupting strict subsets `C₁ ⊊ S` and `C₂ ⊊ S`—even when
     `C₁ ∪ C₂ = S` covers every party—as long as `hRef ∈ S` satisfies `hRef ∉ C₁ ∩ C₂`, the real
     view equals the secret-independent simulator `proactiveRefreshSimView`
     (`proactiveRefreshView_eq_sim`), yielding
     `Game.advantage (proactiveRefreshGame ... x₀ D) (proactiveRefreshGame ... x₁ D) = 0`
     (`advantage_proactiveRefreshGame_eq_zero`, tracked in `#18284`).
   - When `hRef ∈ C₁ ∩ C₂` and `S ⊆ C₁ ∪ C₂`, `corruptDealerRecoverSk` recovers `x` with
     `Game.advantage = 1` (`advantage_corruptRefreshDealer_eq_one`); when refresh is omitted
     (`z = 0`) and `S ⊆ C₁ ∪ C₂`, `staleRefreshRecoverSk` recovers `x` with `Game.advantage = 1`
     (`advantage_staleRefreshDistinguish_eq_one`, `advantage_staleRefreshKeyRecovery_eq_one`).
4. **Checked Presignature-Reuse Key-Recovery Attack Witness (`presigReuseRecoverInvNonce`,
   `presigReuseRecoverEffNonce`, `presigReuseRecoverSk`, `presigReuseKeyRecoveryGame`):**
   - Reusing the same presignature across any two distinct messages `m₁ ≠ m₂` with `∑ k_i ≠ 0`
     forces `s₁ ≠ s₂` (`presigReuse_s_ne`), recovers `k = (s₁ - s₂) * (m₁ - m₂)⁻¹` and
     `k⁻¹ = (m₁ - m₂) * (s₁ - s₂)⁻¹`, recovers the exact aggregate secret key
     `x = r⁻¹ * (s₁ * k⁻¹ - m₁)` (`presigReuseRecoverSk_eq_secretKey`), and wins
     `presigReuseKeyRecoveryGame` with exact `Game.advantage = 1`
     (`advantage_presigReuseKeyRecoveryGame_eq_one`).

## Scope

All theorems are fixed-instance algebraic and exact-`PMF` steps over prime-order groups
(`[Fact q.Prime]`, `[AddCommGroup G]`, `[Module (ZMod q) G]`) using canonical `Game.advantage`
(`ℝ≥0`). Remaining milestones toward full multi-party threshold ECDSA security—round-1 commitment
to the group element `Γ_i = γ_i • g` paired with a ZK proof of knowledge of `γ_i` (never revealing
`γ_i`), interactive zero-knowledge proofs of `MtA` consistency (`Π^enc`, `Π^aff-g`, `Π^log*`),
Paillier IND-CPA/DCR initiator privacy, UC composability, full ECDSA EUF-CMA unforgeability in the
multi-query ROM/GGM, and word-level strict-PPT realizations—remain open and are tracked in
`#18284`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresignSecrets`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresignMtATranscript`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresignPublicData`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.Presignature`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presignBuild`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.onlinePartialSign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.onlineAggregate`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign`: GG20 / CGGMP21 presigning
  and online signing.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.RerandPresignature`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandPresignSign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandGG20Presign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.PresigOpening`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandTargetGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandRxTargetGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.naivePresigMalleabilityGame`: presignature
  rerandomization, uniform-shift target games, and naive malleability games.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.additiveShareFromFree`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.proactiveRefresh`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.MobileAdvView`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.proactiveRefreshSimView`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.proactiveRefreshGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.corruptDealerRecoverSk`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.staleRefreshRecoverSk`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.staleRefreshGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.staleRefreshKeyRecoveryGame`: proactive
  zero-sharing refresh and mobile-adversary games.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverInvNonce`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverEffNonce`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverSk`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseKeyRecoveryGame`: presignature-reuse
  nonce and key recovery.

## Main results

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_eq_ecdsaSign`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.thresholdECDSASign_shamir_correct`: threshold
  ECDSA signing correctness.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandPresignSign_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.rerandGG20Sign_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_rerandTargetGame_le`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_rerandRxTargetGame_le`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_naiveGammaShiftMalleability_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_naiveDeltaShiftMalleability_eq_one`:
  presignature rerandomization, uniform-shift target bounds (tracked in `#18284`), and naive
  malleability witnesses.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_proactiveRefresh`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.proactiveRefreshView_eq_sim`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_proactiveRefreshGame_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_corruptRefreshDealer_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_staleRefreshDistinguish_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_staleRefreshKeyRecovery_eq_one`:
  proactive refresh key preservation, mobile-adversary zero-advantage privacy (tracked in `#18284`),
  corrupt-dealer recovery, and stale-refresh attacks.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuse_s_ne`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverInvNonce_eq`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverEffNonce_eq`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.presigReuseRecoverSk_eq_secretKey`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_presigReuseKeyRecoveryGame_eq_one`:
  presignature-reuse key-recovery exactness and `Game.advantage = 1` witness.

## References

* [R. Gennaro, S. Goldfeder, *One Round Threshold ECDSA with Identifiable
  Abort*][GennaroGoldfeder2020].
* [R. Canetti, R. Gennaro, S. Goldfeder, N. Makriyannis, U. Peled, *UC Non-Interactive, Proactive,
  Threshold ECDSA with Identifiable Aborts*][CanettiGennaroGoldfederMakriyannisPeled2021].
* [J. Groth, V. Shoup, *On the Security of ECDSA with Additive Key Derivation and
  Presignatures*][GrothShoup2022].
* [A. Herzberg, S. Jarecki, H. Krawczyk, M. Yung, *Proactive Secret Sharing Or: How to Cope With
  Perpetual Leakage*][HerzbergJareckiKrawczykYung1995].
* [D. Johnson, A. Menezes, S. Vanstone, *The Elliptic Curve Digital Signature Algorithm
  (ECDSA)*][JohnsonMenezesVanstone2001].
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.ThresholdECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. GG20 / CGGMP21 Presigning, Online Signing, and Full Correctness -/

section Signing

/-- Secret per-party presigning inputs held by committee members: additive inverse-nonce shares
`k_i` (`∑ k_i = k ≠ 0`) and additive masking shares `γ_i` (`∑ γ_i = γ ≠ 0`). -/
@[ext] structure PresignSecrets (Party : Type*) (q : ℕ) where
  /-- Additive share `k_i` of the inverse ephemeral nonce `k = ∑ k_i`. -/
  kShare : Party → ZMod q
  /-- Additive share `γ_i` of the masking scalar `γ = ∑ γ_i`. -/
  gammaShare : Party → ZMod q

/-- Pairwise `MtA` transcript matrices produced during GG20 / CGGMP21 presigning: `deltaMtA`
computes `k * γ` and `sigmaMtA` computes `k * x`. -/
@[ext] structure PresignMtATranscript (Party : Type*) (q : ℕ) where
  /-- Pairwise `MtA` outputs for the product `(∑ k_i) * (∑ γ_j)`. -/
  deltaMtA : MtAMatrix Party q
  /-- Pairwise `MtA` outputs for the product `(∑ k_i) * (∑ x_j)`. -/
  sigmaMtA : MtAMatrix Party q

/-- Public data revealed by the presigning phase: per-party `Γ_i = γ_i • g` and `δ_i`, aggregate
`Γ = ∑ Γ_i` and `δ = ∑ δ_i`, nonce point `R = δ⁻¹ • Γ`, and `x`-coordinate `r = rx R`. -/
@[ext] structure PresignPublicData (Party : Type*) (q : ℕ) (G : Type) where
  /-- Per-party masking group commitment `Γ_i = γ_i • g`. -/
  gammaPoint : Party → G
  /-- Per-party additive share `δ_i` of `k * γ`. -/
  deltaShare : Party → ZMod q
  /-- Aggregate masking point `Γ = ∑ i ∈ S, Γ_i`. -/
  gammaAgg : G
  /-- Aggregate revealed scalar `δ = ∑ i ∈ S, δ_i`. -/
  delta : ZMod q
  /-- Derived ECDSA nonce point `R = δ⁻¹ • Γ`. -/
  noncePoint : G
  /-- Projected `x`-coordinate `r = rx R`. -/
  r : ZMod q

/-- Completed GG20 / CGGMP21 presignature combining public nonce data with each party's retained
secret shares `k_i` and `σ_i` (where `∑ σ_i = k * x`). -/
@[ext] structure Presignature (Party : Type*) (q : ℕ) (G : Type) where
  /-- Public presignature data `(Γ_i, δ_i, Γ, δ, R, r)`. -/
  pub : PresignPublicData Party q G
  /-- Retained per-party additive inverse-nonce share `k_i`. -/
  kShare : Party → ZMod q
  /-- Retained per-party additive share `σ_i` of `k * x`. -/
  sigmaShare : Party → ZMod q

variable {q : ℕ} {Party : Type*} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Execute the offline presigning phase over committee `S` from additive key shares `xShare`,
presigning secrets `sec`, and pairwise `MtA` transcript `mta`. -/
@[expose] def presignBuild [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) : Presignature Party q G :=
  let gammaPoint : Party → G := fun i => sec.gammaShare i • g
  let deltaShare : Party → ZMod q :=
    committeeMulShare S sec.kShare sec.gammaShare mta.deltaMtA
  let sigmaShare : Party → ZMod q :=
    committeeMulShare S sec.kShare xShare mta.sigmaMtA
  let gammaAgg : G := ∑ i ∈ S, gammaPoint i
  let delta : ZMod q := ∑ i ∈ S, deltaShare i
  let noncePoint : G := delta⁻¹ • gammaAgg
  { pub := ⟨gammaPoint, deltaShare, gammaAgg, delta, noncePoint, rx noncePoint⟩
    kShare := sec.kShare
    sigmaShare := sigmaShare }

/-- Online signing partial signature `s_i = k_i * m' + r * σ_i` produced by party `i` from a
completed `Presignature` and message hash `m'`. -/
@[expose] def onlinePartialSign (presig : Presignature Party q G) (m' : ZMod q) (i : Party) :
    ZMod q :=
  presig.kShare i * m' + presig.pub.r * presig.sigmaShare i

/-- Aggregate partial signatures `partialSigs` over committee `S` into the ECDSA pair `(r, ∑ s_i)`.
-/
@[expose] def onlineAggregate (S : Finset Party) (presig : Presignature Party q G)
    (partialSigs : Party → ZMod q) : ZMod q × ZMod q :=
  (presig.pub.r, ∑ i ∈ S, partialSigs i)

/-- Complete GG20 / CGGMP21 threshold ECDSA signing pipeline: build the presignature via pairwise
`MtA` and aggregate honest online partial signatures on message hash `m'`. -/
@[expose] def thresholdECDSASign [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) (m' : ZMod q) : ZMod q × ZMod q :=
  let presig := presignBuild S g rx xShare sec mta
  onlineAggregate S presig (onlinePartialSign presig m')

/-- When `mta.deltaMtA` is valid on `S`, the revealed aggregate scalar `δ` equals
`(∑ k_i) * (∑ γ_i)`. -/
theorem presignBuild_delta [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare) :
    (presignBuild S g rx xShare sec mta).pub.delta =
      (∑ i ∈ S, sec.kShare i) * (∑ i ∈ S, sec.gammaShare i) :=
  sum_committeeMulShare S sec.kShare sec.gammaShare mta.deltaMtA hδ

/-- When `mta.deltaMtA` is valid on `S`, `k = ∑ k_i ≠ 0`, and `γ = ∑ γ_i ≠ 0`, the presignature
nonce point `R = δ⁻¹ • Γ` equals `k⁻¹ • g` (canceling the masking scalar `γ`). -/
theorem presignBuild_noncePoint [Fact q.Prime] [DecidableEq Party] (S : Finset Party) (g : G)
    (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare) :
    (presignBuild S g rx xShare sec mta).pub.noncePoint =
      (∑ i ∈ S, sec.kShare i)⁻¹ • g := by
  have hδeq := presignBuild_delta S g rx xShare sec mta hδ
  have hδne : (presignBuild S g rx xShare sec mta).pub.delta ≠ 0 := hδeq ▸ mul_ne_zero hk hγ
  apply (smul_right_inj hδne).mp
  change (presignBuild S g rx xShare sec mta).pub.delta •
      ((presignBuild S g rx xShare sec mta).pub.delta⁻¹ • ∑ i ∈ S, sec.gammaShare i • g) = _
  rw [smul_smul, mul_inv_cancel₀ hδne, one_smul, ← Finset.sum_smul, smul_smul, hδeq,
    mul_comm (∑ i ∈ S, sec.kShare i), mul_assoc, mul_inv_cancel₀ hk, mul_one]

/-- Aggregate online signature scalar `s = ∑ s_i` equals `k * (m' + r * x)` whenever `sigmaMtA` is
valid on `S`. -/
theorem thresholdECDSASign_snd [DecidableEq Party] (S : Finset Party) (g : G) (rx : G → ZMod q)
    (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) (m' : ZMod q)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    (thresholdECDSASign S g rx xShare sec mta m').2 =
      (∑ i ∈ S, sec.kShare i) *
        (m' + (presignBuild S g rx xShare sec mta).pub.r * (∑ i ∈ S, xShare i)) := by
  simp only [thresholdECDSASign, onlineAggregate, onlinePartialSign, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hsumσ : ∑ i ∈ S, (presignBuild S g rx xShare sec mta).sigmaShare i =
      (∑ i ∈ S, sec.kShare i) * (∑ i ∈ S, xShare i) :=
    sum_committeeMulShare S sec.kShare xShare mta.sigmaMtA hσ
  change (∑ i ∈ S, sec.kShare i) * m' +
      (presignBuild S g rx xShare sec mta).pub.r *
        (∑ i ∈ S, (presignBuild S g rx xShare sec mta).sigmaShare i) = _
  rw [hsumσ]
  ring

/-- **Exact equivalence with single-party ECDSA signing** ([GennaroGoldfeder2020];
[CanettiGennaroGoldfederMakriyannisPeled2021]): when `∑ x_i = xUnit`, `k = ∑ k_i ≠ 0`,
`γ = ∑ γ_i ≠ 0`, and both `MtA` matrices are valid on `S`, `thresholdECDSASign` produces the exact
same `(r, s)` pair as `ecdsaSign g rx xUnit (Units.mk0 k hk)⁻¹ m'`. -/
theorem thresholdECDSASign_eq_ecdsaSign [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ} (xShare : Party → ZMod q)
    (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : PresignSecrets Party q) (mta : PresignMtATranscript Party q) (m' : ZMod q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    thresholdECDSASign S g rx xShare sec mta m' =
      ecdsaSign g rx xUnit (Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ m' := by
  have hR : (presignBuild S g rx xShare sec mta).pub.noncePoint =
      (((Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ : (ZMod q)ˣ) : ZMod q) • g := by
    rw [presignBuild_noncePoint S g rx xShare sec mta hk hγ hδ, Units.val_inv_eq_inv_val,
      Units.val_mk0]
  have hr : (presignBuild S g rx xShare sec mta).pub.r =
      rx ((((Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ : (ZMod q)ˣ) : ZMod q) • g) :=
    congrArg rx hR
  refine Prod.ext hr ?_
  rw [thresholdECDSASign_snd S g rx xShare sec mta m' hσ, hx, hr]
  simp only [ecdsaSign, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]

/-- **Full Threshold ECDSA Signing Correctness**: for `g ≠ 0`, every non-degenerate signature
`(r, s)` (`r ≠ 0`, `s ≠ 0`) produced by `thresholdECDSASign` verifies under `ecdsaVerify` for the
joint public key `ecdsaPublicKey g xUnit`. -/
theorem thresholdECDSASign_correct [Fact q.Prime] [DecidableEq Party] [DecidableEq G]
    (S : Finset Party) (g : G) (hg : g ≠ 0) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ}
    (xShare : Party → ZMod q) (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : PresignSecrets Party q) (mta : PresignMtATranscript Party q) (m' : ZMod q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare)
    (hr : (thresholdECDSASign S g rx xShare sec mta m').1 ≠ 0)
    (hs : (thresholdECDSASign S g rx xShare sec mta m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (thresholdECDSASign S g rx xShare sec mta m') = true := by
  have heq := thresholdECDSASign_eq_ecdsaSign S g rx xShare hx sec mta m' hk hγ hδ hσ
  rw [heq] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g hg rx xUnit (Units.mk0 (∑ i ∈ S, sec.kShare i) hk)⁻¹ m' hr hs

/-- **End-to-end Shamir-initialized threshold ECDSA correctness**: for `g ≠ 0`, converting Shamir
shares of `xUnit` on any authorized committee `S` via `shamirToAdditive` and running
`thresholdECDSASign` produces a signature accepted by `ecdsaVerify`. -/
theorem thresholdECDSASign_shamir_correct [Fact q.Prime] [Fintype Party] [DecidableEq Party]
    [DecidableEq G] (params : Shamir.Params (ZMod q) Party) (rand : Shamir.Randomness params)
    {xUnit : (ZMod q)ˣ} {S : Finset Party} (hS : Shamir.authorized params S)
    (g : G) (hg : g ≠ 0) (rx : G → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) (m' : ZMod q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare
      (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))))
    (hr : (thresholdECDSASign S g rx
      (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))) sec mta m').1 ≠ 0)
    (hs : (thresholdECDSASign S g rx
      (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))) sec mta m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (thresholdECDSASign S g rx
        (shamirToAdditive params S (Shamir.share params rand (xUnit : ZMod q))) sec mta m') =
      true :=
  thresholdECDSASign_correct S g hg rx _
    (sum_shamirToAdditive params rand (xUnit : ZMod q) hS) sec mta m' hk hγ hδ hσ hr hs

end Signing

/-! ### 2. Presigning Non-Malleability, Rerandomization, and Naive Malleability Witness -/

section NonMalleability

variable {q : ℕ} {Party : Type*} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Secret shares for an additively rerandomizable threshold ECDSA presignature
([GrothShoup2022]): additive effective-nonce shares `u_i` (`R = (∑ u_i) • g`) and masking shares
`γ_i` (`∑ γ_i = γ ≠ 0`). -/
@[ext] structure RerandPresignSecrets (Party : Type*) (q : ℕ) where
  /-- Additive share `u_i` of the effective nonce `u = ∑ u_i` (`R = u • g`). -/
  uShare : Party → ZMod q
  /-- Additive share `γ_i` of the masking scalar `γ = ∑ γ_i`. -/
  gammaShare : Party → ZMod q

/-- Pairwise `MtA` matrices for an additively rerandomizable presignature: `ugMtA` computes
`(∑ u_i) * (∑ γ_j)` and `gxMtA` computes `(∑ γ_i) * (∑ x_j)`. -/
@[ext] structure RerandPresignMtA (Party : Type*) (q : ℕ) where
  /-- Pairwise `MtA` outputs for `u * γ`. -/
  ugMtA : MtAMatrix Party q
  /-- Pairwise `MtA` outputs for `γ * x`. -/
  gxMtA : MtAMatrix Party q

/-- Additively rerandomizable threshold ECDSA presignature supporting online additive nonce shifts
`R' = R + τ • g` with zero additional `MtA` rounds. -/
@[ext] structure RerandPresignature (Party : Type*) (q : ℕ) (G : Type) where
  /-- Unshifted aggregate nonce point `R = ∑ i ∈ S, u_i • g`. -/
  noncePoint : G
  /-- Retained masking shares `γ_i`. -/
  gammaShare : Party → ZMod q
  /-- Additive shares `δ_i` of `u * γ`. -/
  deltaShare : Party → ZMod q
  /-- Additive shares `w_i` of `γ * x`. -/
  wShare : Party → ZMod q

/-- Build an additively rerandomizable presignature over committee `S`. -/
@[expose] def rerandPresignBuild [DecidableEq Party] (S : Finset Party) (g : G)
    (xShare : Party → ZMod q) (sec : RerandPresignSecrets Party q)
    (mta : RerandPresignMtA Party q) : RerandPresignature Party q G where
  noncePoint := ∑ i ∈ S, sec.uShare i • g
  gammaShare := sec.gammaShare
  deltaShare := committeeMulShare S sec.uShare sec.gammaShare mta.ugMtA
  wShare := committeeMulShare S sec.gammaShare xShare mta.gxMtA

/-- Algebraic threshold realization (via the Bar-Ilan–Beaver online inversion trick on `u * γ` and
`γ * x`) of additive presignature rerandomization `R' = R + τ • g` inspired by [GrothShoup2022]:
each party shifts `δ'_i = δ_i + τ * γ_i`, reveals `δ' = ∑ δ'_i = (u + τ) * γ`, and outputs partial
signature `s_i = δ'⁻¹ * (γ_i * m' + r' * w_i)` where `r' = rx (R + τ • g)`. -/
@[expose] def rerandPresignSign (S : Finset Party) (g : G) (rx : G → ZMod q)
    (presig : RerandPresignature Party q G) (τ m' : ZMod q) : ZMod q × ZMod q :=
  let r' := rx (presig.noncePoint + τ • g)
  let delta' := ∑ i ∈ S, (presig.deltaShare i + τ * presig.gammaShare i)
  let s' := ∑ i ∈ S, delta'⁻¹ * (presig.gammaShare i * m' + r' * presig.wShare i)
  (r', s')

/-- **Additive rerandomized presignature equivalence with `ecdsaSign`**: shifting `R` to
`R' = R + τ • g` produces `ecdsaSign g rx xUnit (Units.mk0 (u + τ) huτ) m'`. -/
theorem rerandPresignSign_eq_ecdsaSign [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ} (xShare : Party → ZMod q)
    (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : RerandPresignSecrets Party q) (mta : RerandPresignMtA Party q) (τ m' : ZMod q)
    (huτ : (∑ i ∈ S, sec.uShare i) + τ ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hug : mta.ugMtA.ValidOn S sec.uShare sec.gammaShare)
    (hgx : mta.gxMtA.ValidOn S sec.gammaShare xShare) :
    rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m' =
      ecdsaSign g rx xUnit (Units.mk0 ((∑ i ∈ S, sec.uShare i) + τ) huτ) m' := by
  have hR' : (rerandPresignBuild S g xShare sec mta).noncePoint + τ • g =
      (((Units.mk0 ((∑ i ∈ S, sec.uShare i) + τ) huτ : (ZMod q)ˣ) : ZMod q)) • g := by
    change (∑ i ∈ S, sec.uShare i • g) + τ • g = _
    rw [← Finset.sum_smul, ← add_smul, Units.val_mk0]
  have hδ' :
      ∑ i ∈ S,
          ((rerandPresignBuild S g xShare sec mta).deltaShare i +
            τ * (rerandPresignBuild S g xShare sec mta).gammaShare i) =
        ((∑ i ∈ S, sec.uShare i) + τ) * (∑ i ∈ S, sec.gammaShare i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ i ∈ S, committeeMulShare S sec.uShare sec.gammaShare mta.ugMtA i) +
        τ * (∑ i ∈ S, sec.gammaShare i) = _
    rw [sum_committeeMulShare S sec.uShare sec.gammaShare mta.ugMtA hug]
    ring
  have hw : ∑ i ∈ S, (rerandPresignBuild S g xShare sec mta).wShare i =
      (∑ i ∈ S, sec.gammaShare i) * (xUnit : ZMod q) := by
    change ∑ i ∈ S, committeeMulShare S sec.gammaShare xShare mta.gxMtA i = _
    rw [sum_committeeMulShare S sec.gammaShare xShare mta.gxMtA hgx, hx]
  refine Prod.ext (congrArg rx hR') ?_
  simp only [rerandPresignSign, ecdsaSign, hR', ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, hδ', hw, Units.val_mk0]
  change (((∑ i ∈ S, sec.uShare i) + τ) * (∑ i ∈ S, sec.gammaShare i))⁻¹ *
      ((∑ i ∈ S, sec.gammaShare i) * m' +
        rx (((∑ i ∈ S, sec.uShare i) + τ) • g) *
          ((∑ i ∈ S, sec.gammaShare i) * (xUnit : ZMod q))) = _
  field_simp [huτ, hγ]

/-- **Additive rerandomized presignature verification** ([GrothShoup2022]): for `g ≠ 0`, any
non-degenerate signature produced by `rerandPresignSign` with shift `R' = R + τ • g` verifies under
`ecdsaVerify`. -/
theorem rerandPresignSign_correct [Fact q.Prime] [DecidableEq Party] [DecidableEq G]
    (S : Finset Party) (g : G) (hg : g ≠ 0) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ}
    (xShare : Party → ZMod q) (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : RerandPresignSecrets Party q) (mta : RerandPresignMtA Party q) (τ m' : ZMod q)
    (huτ : (∑ i ∈ S, sec.uShare i) + τ ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hug : mta.ugMtA.ValidOn S sec.uShare sec.gammaShare)
    (hgx : mta.gxMtA.ValidOn S sec.gammaShare xShare)
    (hr : (rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m').1 ≠ 0)
    (hs : (rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (rerandPresignSign S g rx (rerandPresignBuild S g xShare sec mta) τ m') = true := by
  have heq := rerandPresignSign_eq_ecdsaSign S g rx xShare hx sec mta τ m' huτ hγ hug hgx
  rw [heq] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g hg rx xUnit
    (Units.mk0 ((∑ i ∈ S, sec.uShare i) + τ) huτ) m' hr hs

/-- Multiplicative rerandomization of a GG20 / CGGMP21 `Presignature` by a nonzero scalar
`τ : (ZMod q)ˣ`: maps `R ↦ τ⁻¹ • R`, `r ↦ rx (τ⁻¹ • R)`, `k_i ↦ τ * k_i`, and `σ_i ↦ τ * σ_i`.
Note that `pub.delta`, `pub.gammaAgg`, `pub.gammaPoint`, and `pub.deltaShare` retain their
pre-rerandomization values while `pub.noncePoint` and `pub.r` are updated. -/
@[expose] def rerandGG20Presign (rx : G → ZMod q) (presig : Presignature Party q G)
    (τ : (ZMod q)ˣ) : Presignature Party q G :=
  let R' := (τ : ZMod q)⁻¹ • presig.pub.noncePoint
  { pub := { presig.pub with noncePoint := R', r := rx R' }
    kShare := fun i => (τ : ZMod q) * presig.kShare i
    sigmaShare := fun i => (τ : ZMod q) * presig.sigmaShare i }

/-- **Multiplicative GG20 rerandomized presignature verification**: for `g ≠ 0`, scaling a valid
GG20 presignature by `τ : (ZMod q)ˣ` produces a signature verified by `ecdsaVerify`. -/
theorem rerandGG20Sign_correct [Fact q.Prime] [DecidableEq Party] [DecidableEq G]
    (S : Finset Party) (g : G) (hg : g ≠ 0) (rx : G → ZMod q) {xUnit : (ZMod q)ˣ}
    (xShare : Party → ZMod q) (hx : ∑ i ∈ S, xShare i = (xUnit : ZMod q))
    (sec : PresignSecrets Party q) (mta : PresignMtATranscript Party q)
    (τ : (ZMod q)ˣ) (m' : ZMod q)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare)
    (hr : (onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
      (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m')).1 ≠ 0)
    (hs : (onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
      (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m')).2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g xUnit) m'
      (onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
        (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m')) =
      true := by
  let kUnit : (ZMod q)ˣ := τ * Units.mk0 (∑ i ∈ S, sec.kShare i) hk
  have hR' : (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ).pub.noncePoint =
      ((kUnit⁻¹ : (ZMod q)ˣ) : ZMod q) • g := by
    simp only [rerandGG20Presign, presignBuild_noncePoint S g rx xShare sec mta hk hγ hδ,
      smul_smul, kUnit, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0, mul_inv]
  have heq :
      onlineAggregate S (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ)
        (onlinePartialSign (rerandGG20Presign rx (presignBuild S g rx xShare sec mta) τ) m') =
      ecdsaSign g rx xUnit kUnit⁻¹ m' := by
    refine Prod.ext (congrArg rx hR') ?_
    simp only [onlineAggregate, onlinePartialSign, rerandGG20Presign, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ecdsaSign]
    have hsumσ : ∑ i ∈ S, (presignBuild S g rx xShare sec mta).sigmaShare i =
        (∑ i ∈ S, sec.kShare i) * (xUnit : ZMod q) := by
      change ∑ i ∈ S, committeeMulShare S sec.kShare xShare mta.sigmaMtA i = _
      rw [sum_committeeMulShare S sec.kShare xShare mta.sigmaMtA hσ, hx]
    have hR'' : (τ : ZMod q)⁻¹ • (presignBuild S g rx xShare sec mta).pub.noncePoint =
        ((kUnit⁻¹ : (ZMod q)ˣ) : ZMod q) • g := hR'
    rw [hR'', hsumσ]
    change (τ : ZMod q) * ((∑ i ∈ S, sec.kShare i) * m') +
        rx (((kUnit⁻¹ : (ZMod q)ˣ) : ZMod q) • g) *
          ((τ : ZMod q) * ((∑ i ∈ S, sec.kShare i) * (xUnit : ZMod q))) = _
    simp only [kUnit, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_mk0, inv_inv]
    ring
  rw [heq] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g hg rx xUnit kUnit⁻¹ m' hr hs

/-- Per-party presignature opening `(Γ_i, δ_i)` revealed during presigning assembly. -/
@[ext] structure PresigOpening (q : ℕ) (G : Type) where
  /-- Revealed masking point `Γ_i`. -/
  gammaPoint : G
  /-- Revealed additive `δ_i` share. -/
  deltaShare : ZMod q

/-- Assemble the presignature nonce point `R = (∑ δ_i)⁻¹ • (∑ Γ_i)` from committee openings. -/
@[expose] def assembleNoncePoint (S : Finset Party) (ops : Party → PresigOpening q G) : G :=
  (∑ i ∈ S, (ops i).deltaShare)⁻¹ • (∑ i ∈ S, (ops i).gammaPoint)

private theorem advantage_map_decide_uniform_le {α : Type} [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] {k : ℕ}
    (hcard : (Finset.univ.filter p).card ≤ k) :
    Game.advantage ((PMF.uniformOfFintype α).map fun a => decide (p a)) (PMF.pure false) ≤
      (k : ℝ≥0) / (Fintype.card α : ℝ≥0) := by
  classical
  let bad : Finset α := Finset.univ.filter p
  have hagree : ∀ a : α, a ∉ bad → PMF.pure (decide (p a)) = PMF.pure false := by
    intro a ha
    have hnot : ¬ p a := by simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and] using ha
    simp only [hnot, decide_false]
  have hbind : (PMF.uniformOfFintype α).map (fun a => decide (p a)) =
      (PMF.uniformOfFintype α).bind fun a => PMF.pure (decide (p a)) := by
    rw [← PMF.bind_pure_comp]
    rfl
  have hconst : (PMF.pure false : Game) =
      (PMF.uniformOfFintype α).bind fun _ => PMF.pure false := (PMF.bind_const _ _).symm
  have hadv := Game.advantage_bind_uniformOfFintype_of_notMem_le bad
    (fun a => PMF.pure (decide (p a))) (fun _ => PMF.pure false) hagree
  rw [← hbind, ← hconst] at hadv
  exact hadv.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard) zero_le)

/-- Uniform-shift rerandomization target-hitting game (single-draw step after [GrothShoup2022];
tracked in `#18284`): given a fixed nonce point `R : G` and target set `T : Finset G`, draws a
single uniform shift `τ ← U(ZMod q)` and outputs `true` iff `R + τ • g ∈ T`. -/
@[expose] noncomputable def rerandTargetGame (q : ℕ) [NeZero q] [Module (ZMod q) G] [DecidableEq G]
    (g R : G) (T : Finset G) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun τ => decide (R + τ • g ∈ T)

/-- Fixed-instance exact-PMF step toward uniform-shift rerandomization target-hitting bounds
(single-draw step after [GrothShoup2022]; tracked in `#18284`): over a prime-order group with
`g ≠ 0`, for any fixed (even mauled) nonce point `R` and target set `T`, a single uniform additive
shift `R + τ • g` lands in `T` with `Game.advantage ≤ T.card / q` (multi-query oracle interaction
and PPT realization remain open in `#18284`). -/
theorem advantage_rerandTargetGame_le [Fact q.Prime] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (R : G) (T : Finset G) :
    Game.advantage (rerandTargetGame q g R T) (PMF.pure false) ≤ (T.card : ℝ≥0) / (q : ℝ≥0) := by
  have hinj : Function.Injective (fun τ : ZMod q => R + τ • g) :=
    (add_right_injective R).comp (smul_left_injective (ZMod q) hg)
  have hcard : (Finset.univ.filter fun τ : ZMod q => R + τ • g ∈ T).card ≤ T.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
    exact (Finset.mem_filter.mp hτ).2
  simpa only [rerandTargetGame, ZMod.card] using
    advantage_map_decide_uniform_le (fun τ : ZMod q => R + τ • g ∈ T) hcard

/-- Uniform-shift rerandomization `x`-coordinate target-hitting game (single-draw step after
[GrothShoup2022]; tracked in `#18284`): outputs `true` iff `rx (R + τ • g) = rTarget` for a single
uniform shift `τ ← U(ZMod q)`. -/
@[expose] noncomputable def rerandRxTargetGame [NeZero q] (g : G) (rx : G → ZMod q)
    (R : G) (rTarget : ZMod q) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun τ => decide (rx (R + τ • g) = rTarget)

/-- Fixed-instance exact-PMF step toward uniform-shift rerandomization `x`-coordinate
target-hitting bounds (single-draw step after [GrothShoup2022]; tracked in `#18284`): for any
`[NeZero q]`, fixed `R = u • g`, target `rTarget`, and fiber-size bound
`hfiber : (Finset.univ.filter fun a : ZMod q => rx (a • g) = rTarget).card ≤ k`, a single uniform
shift hits `rTarget` with `Game.advantage ≤ k / q`. This captures `x mod q` wraparound on
prime-order elliptic curves `E(𝔽_p)` (`k = 4` when `q < p < 2q` with `rTarget ≠ 0` and `rx 0 = 0`,
`k = 2 * ⌈p / q⌉` in general for `rTarget ≠ 0`, `k = 3` at `rTarget = 0` when `q > p` with
`(0, ±y) ∈ E(𝔽_p)` and `rx 0 = 0`, and `k = 2` on 2-to-1 fibers; multi-query oracle interaction and
PPT realization remain open in `#18284`). -/
theorem advantage_rerandRxTargetGame_le [NeZero q] (g : G) (rx : G → ZMod q)
    (u rTarget : ZMod q) {k : ℕ}
    (hfiber : (Finset.univ.filter fun a : ZMod q => rx (a • g) = rTarget).card ≤ k) :
    Game.advantage (rerandRxTargetGame g rx (u • g) rTarget) (PMF.pure false) ≤
      (k : ℝ≥0) / (q : ℝ≥0) := by
  have hcard : (Finset.univ.filter fun τ : ZMod q => rx (u • g + τ • g) = rTarget).card ≤ k := by
    refine le_trans (le_of_eq ?_) hfiber
    refine Finset.card_bij (fun τ _ => u + τ)
      (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [add_smul]; exact (Finset.mem_filter.mp hτ).2⟩)
      (fun _ _ _ _ h => add_left_cancel h)
      (fun a ha => ⟨a - u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← add_smul, add_sub_cancel]; exact (Finset.mem_filter.mp ha).2⟩, add_sub_cancel u a⟩)
  simpa only [rerandRxTargetGame, ZMod.card] using
    advantage_map_decide_uniform_le (fun τ : ZMod q => rx (u • g + τ • g) = rTarget) hcard

/-- Naive presignature malleability game (omitting round-1 commitment/consistency checks): a rushing
adversary controlling a single party `a ∈ S` sees all honest openings `hon`, outputs a replacement
opening `advOp`, and wins iff the resulting nonce point equals the adversary's chosen `R_target`.
-/
@[expose] noncomputable def naivePresigMalleabilityGame [DecidableEq Party] [DecidableEq G]
    (S : Finset Party) (a : Party) (hon : Party → PresigOpening q G) (R_target : G)
    (A : (Party → PresigOpening q G) → PMF (PresigOpening q G)) : Game :=
  (A hon).map fun advOp =>
    decide (assembleNoncePoint S (Function.update hon a advOp) = R_target)

/-- Rushing adversary opening shifting `Γ_a` by `δ_hon • (R_target - R_hon)` while keeping `δ_a`
unchanged, forcing `assembleNoncePoint` to equal any arbitrary target point `R_target`. -/
@[expose] def naiveGammaShiftOpening (S : Finset Party) (a : Party)
    (hon : Party → PresigOpening q G) (R_target : G) : PresigOpening q G where
  gammaPoint := (hon a).gammaPoint +
    (∑ i ∈ S, (hon i).deltaShare) • (R_target - assembleNoncePoint S hon)
  deltaShare := (hon a).deltaShare

/-- Rushing adversary opening shifting `δ_a` by scalar offset `Δ` while keeping `Γ_a` unchanged. -/
@[expose] def naiveDeltaShiftOpening (a : Party) (hon : Party → PresigOpening q G)
    (Δ : ZMod q) : PresigOpening q G where
  gammaPoint := (hon a).gammaPoint
  deltaShare := (hon a).deltaShare + Δ

private theorem sum_update_add_of_mem [DecidableEq Party] {M : Type*} [AddCommGroup M]
    (S : Finset Party) {a : Party} (ha : a ∈ S) (f : Party → M) (d : M) :
    ∑ i ∈ S, Function.update f a (f a + d) i = (∑ i ∈ S, f i) + d := by
  rw [Finset.sum_update_of_mem ha, ← Finset.erase_eq, ← Finset.add_sum_erase S f ha]
  abel

/-- Algebraic shift identity for `naiveGammaShiftOpening`: whenever `δ_hon ≠ 0`, shifting `Γ_a` by
`δ_hon • (R_target - R_hon)` forces the assembled nonce point to equal `R_target`. -/
theorem assembleNoncePoint_naiveGammaShift [Fact q.Prime] [DecidableEq Party]
    (S : Finset Party) {a : Party} (ha : a ∈ S) (hon : Party → PresigOpening q G)
    (hδ : ∑ i ∈ S, (hon i).deltaShare ≠ 0) (R_target : G) :
    assembleNoncePoint S (Function.update hon a (naiveGammaShiftOpening S a hon R_target)) =
      R_target := by
  have hδsum :
      ∑ i ∈ S, (Function.update hon a (naiveGammaShiftOpening S a hon R_target) i).deltaShare =
        ∑ i ∈ S, (hon i).deltaShare := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · subst hi
      simp only [Function.update_self, naiveGammaShiftOpening]
    · simp only [Function.update_of_ne hi]
  have hΓsum :
      ∑ i ∈ S, (Function.update hon a (naiveGammaShiftOpening S a hon R_target) i).gammaPoint =
        (∑ i ∈ S, (hon i).gammaPoint) +
          (∑ i ∈ S, (hon i).deltaShare) • (R_target - assembleNoncePoint S hon) := by
    have hfun :
        (fun i => (Function.update hon a (naiveGammaShiftOpening S a hon R_target) i).gammaPoint) =
          Function.update (fun i => (hon i).gammaPoint) a
            ((hon a).gammaPoint +
              (∑ i ∈ S, (hon i).deltaShare) • (R_target - assembleNoncePoint S hon)) := by
      funext i
      by_cases hi : i = a <;> simp [hi, naiveGammaShiftOpening]
    rw [hfun]
    exact sum_update_add_of_mem S ha _ _
  rw [assembleNoncePoint, hδsum, hΓsum, smul_add, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  exact add_sub_cancel _ R_target

/-- Algebraic scaling identity for `naiveDeltaShiftOpening`: whenever `δ_hon ≠ 0`, shifting `δ_a` by
`Δ = (c⁻¹ - 1) * δ_hon` (for any unit `c : (ZMod q)ˣ`) scales the nonce point to `c • R_hon`. -/
theorem assembleNoncePoint_naiveDeltaShift [Fact q.Prime] [DecidableEq Party]
    (S : Finset Party) {a : Party} (ha : a ∈ S) (hon : Party → PresigOpening q G)
    (hδ : ∑ i ∈ S, (hon i).deltaShare ≠ 0) (c : (ZMod q)ˣ) :
    let Δ := ((c : ZMod q)⁻¹ - 1) * ∑ i ∈ S, (hon i).deltaShare
    assembleNoncePoint S (Function.update hon a (naiveDeltaShiftOpening a hon Δ)) =
      (c : ZMod q) • assembleNoncePoint S hon := by
  intro Δ
  have hΓsum :
      ∑ i ∈ S, (Function.update hon a (naiveDeltaShiftOpening a hon Δ) i).gammaPoint =
        ∑ i ∈ S, (hon i).gammaPoint := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · subst hi
      simp only [Function.update_self, naiveDeltaShiftOpening]
    · simp only [Function.update_of_ne hi]
  have hδsum :
      ∑ i ∈ S, (Function.update hon a (naiveDeltaShiftOpening a hon Δ) i).deltaShare =
        (c : ZMod q)⁻¹ * ∑ i ∈ S, (hon i).deltaShare := by
    have hfun :
        (fun i => (Function.update hon a (naiveDeltaShiftOpening a hon Δ) i).deltaShare) =
          Function.update (fun i => (hon i).deltaShare) a ((hon a).deltaShare + Δ) := by
      funext i
      by_cases hi : i = a <;> simp [hi, naiveDeltaShiftOpening]
    rw [hfun, sum_update_add_of_mem S ha _ Δ]
    dsimp only [Δ]
    ring
  have hne : (c : ZMod q)⁻¹ * ∑ i ∈ S, (hon i).deltaShare ≠ 0 :=
    mul_ne_zero (inv_ne_zero c.ne_zero) hδ
  rw [assembleNoncePoint, hΓsum, hδsum, assembleNoncePoint]
  apply (smul_right_inj hne).mp
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul, smul_smul, smul_smul]
  have hcoeff :
      ((c : ZMod q)⁻¹ * ∑ i ∈ S, (hon i).deltaShare) * (c : ZMod q) *
        (∑ i ∈ S, (hon i).deltaShare)⁻¹ = 1 := by
    field_simp [c.ne_zero, hδ]
  rw [hcoeff, one_smul]

/-- Deterministic algebraic malleability witness (`Γ`-shift, `Game.advantage = 1`): when
round-1/round-2 consistency checks are absent and `δ_hon ≠ 0`, a rushing adversary controlling
`a ∈ S` shifts `Γ_a` to force any chosen target nonce point `R_target` with exact
`Game.advantage = 1`. -/
theorem advantage_naiveGammaShiftMalleability_eq_one [Fact q.Prime] [DecidableEq Party]
    [DecidableEq G] (S : Finset Party) {a : Party} (ha : a ∈ S)
    (hon : Party → PresigOpening q G) (hδ : ∑ i ∈ S, (hon i).deltaShare ≠ 0) (R_target : G) :
    Game.advantage
      (naivePresigMalleabilityGame S a hon R_target
        (fun h => PMF.pure (naiveGammaShiftOpening S a h R_target)))
      (PMF.pure false) = 1 := by
  have hgame :
      naivePresigMalleabilityGame S a hon R_target
          (fun h => PMF.pure (naiveGammaShiftOpening S a h R_target)) =
        PMF.pure true := by
    simp only [naivePresigMalleabilityGame, PMF.pure_map,
      assembleNoncePoint_naiveGammaShift S ha hon hδ R_target, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- Deterministic algebraic malleability witness (`δ`-shift, `Game.advantage = 1`): when
round-1/round-2 consistency checks are absent and `δ_hon ≠ 0`, shifting `δ_a` by
`Δ = (c⁻¹ - 1) * δ_hon` forces the nonce point to `c • R_hon` with exact `Game.advantage = 1`. -/
theorem advantage_naiveDeltaShiftMalleability_eq_one [Fact q.Prime] [DecidableEq Party]
    [DecidableEq G] (S : Finset Party) {a : Party} (ha : a ∈ S)
    (hon : Party → PresigOpening q G) (hδ : ∑ i ∈ S, (hon i).deltaShare ≠ 0) (c : (ZMod q)ˣ) :
    Game.advantage
      (naivePresigMalleabilityGame S a hon ((c : ZMod q) • assembleNoncePoint S hon)
        (fun h => PMF.pure (naiveDeltaShiftOpening a h
          (((c : ZMod q)⁻¹ - 1) * ∑ i ∈ S, (h i).deltaShare))))
      (PMF.pure false) = 1 := by
  have hgame :
      naivePresigMalleabilityGame S a hon ((c : ZMod q) • assembleNoncePoint S hon)
          (fun h => PMF.pure (naiveDeltaShiftOpening a h
            (((c : ZMod q)⁻¹ - 1) * ∑ i ∈ S, (h i).deltaShare))) =
        PMF.pure true := by
    simp only [naivePresigMalleabilityGame, PMF.pure_map,
      assembleNoncePoint_naiveDeltaShift S ha hon hδ c, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end NonMalleability

/-! ### 3. Proactive Share Refresh Security Game (HJKY95 / CGGMP21) and Stale-Refresh Attack -/

section ProactiveRefresh

variable {q : ℕ} {Party : Type*}

/-- Additive secret sharing of `x` over committee `S` parameterized by free shares
`r : S.erase p₀ → ZMod q` with pivot party `p₀`: party `p₀` receives `x - ∑ k, r k`, other parties
in `S` receive `r j`, and parties outside `S` receive `0`. -/
@[expose] def additiveShareFromFree [DecidableEq Party] (S : Finset Party) (p₀ : Party)
    (r : S.erase p₀ → ZMod q) (x : ZMod q) (j : Party) : ZMod q :=
  if hj : j ∈ S then
    if hne : j = p₀ then x - ∑ k : S.erase p₀, r k
    else r ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩
  else 0

/-- The sum of `additiveShareFromFree S p₀ r x` over committee `S` equals `x` whenever `p₀ ∈ S`.
-/
@[simp, scoped grind =]
theorem sum_additiveShareFromFree [DecidableEq Party] {S : Finset Party} {p₀ : Party}
    (hp₀ : p₀ ∈ S) (r : S.erase p₀ → ZMod q) (x : ZMod q) :
    ∑ j ∈ S, additiveShareFromFree S p₀ r x j = x := by
  rw [← Finset.add_sum_erase S _ hp₀]
  have hat : additiveShareFromFree S p₀ r x p₀ = x - ∑ k : S.erase p₀, r k := by
    simp only [additiveShareFromFree, hp₀, ↓reduceDIte]
  have her :
      ∑ j ∈ S.erase p₀, additiveShareFromFree S p₀ r x j = ∑ k : S.erase p₀, r k := by
    rw [← Finset.sum_attach (S.erase p₀)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkS : k.val ∈ S := Finset.mem_of_mem_erase k.property
    have hkne : k.val ≠ p₀ := (Finset.mem_erase.mp k.property).1
    simp only [additiveShareFromFree, hkS, hkne, ↓reduceDIte]
  rw [hat, her, sub_add_cancel]

/-- Multiparty `n`-of-`n` additive zero-sharing proactive share refresh (as in
[CanettiGennaroGoldfederMakriyannisPeled2021], motivated by [HerzbergJareckiKrawczykYung1995]):
each party `i ∈ S` deals zero-shares `z i j`, and party `j` updates its additive share to
`x'_j = x_j + ∑ i ∈ S, z i j`. -/
@[expose] def proactiveRefresh (S : Finset Party) (xShare : Party → ZMod q)
    (z : Party → Party → ZMod q) (j : Party) : ZMod q :=
  xShare j + ∑ i ∈ S, z i j

/-- **Proactive refresh key preservation**: whenever every party `i ∈ S` deals a valid zero-sharing
(`∑ j ∈ S, z i j = 0`), the refreshed shares sum to the exact same secret key `∑ j ∈ S, x_j`. -/
theorem sum_proactiveRefresh (S : Finset Party) (xShare : Party → ZMod q)
    (z : Party → Party → ZMod q) (hz : ∀ i ∈ S, ∑ j ∈ S, z i j = 0) :
    ∑ j ∈ S, proactiveRefresh S xShare z j = ∑ j ∈ S, xShare j := by
  simp only [proactiveRefresh, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_eq_zero hz, add_zero]

/-- Joint two-epoch view observed by a mobile adversary corrupting coalition `C₁` in epoch 1 and
coalition `C₂` in epoch 2 (possibly with `C₁ ∪ C₂ = S`) during `n`-of-`n` additive proactive share
refresh:
* `epoch1Shares`: epoch-1 shares of parties in `C₁`,
* `refreshMsgs`: transition-phase refresh shares `z_{hRef, j}` received by parties `j ∈ C₁ ∩ C₂`
  corrupted across the refresh boundary,
* `corruptDealerLeak`: the dealer's full outgoing refresh vector `z_{hRef}` if `hRef ∈ C₁ ∩ C₂`
  (and `none` otherwise, since a party in `C₁ \ C₂` is rebooted before refresh and a party in
  `C₂ \ C₁` erases its refresh randomness before epoch-2 corruption),
* `epoch2Shares`: epoch-2 refreshed shares of parties in `C₂`. -/
@[ext] structure MobileAdvView (Party : Type*) [DecidableEq Party]
    (S C₁ C₂ : Finset Party) (q : ℕ) where
  /-- Shares observed from corrupted coalition `C₁` before refresh (epoch 1). -/
  epoch1Shares : C₁ → ZMod q
  /-- Transition-phase refresh shares `z_{hRef, j}` observed by parties in `C₁ ∩ C₂`. -/
  refreshMsgs : (C₁ ∩ C₂ : Finset Party) → ZMod q
  /-- Full outgoing refresh sharing `z_{hRef}` if `hRef ∈ C₁ ∩ C₂`, otherwise `none`. -/
  corruptDealerLeak : Option (S → ZMod q)
  /-- Shares observed from corrupted coalition `C₂` after refresh (epoch 2). -/
  epoch2Shares : C₂ → ZMod q

private theorem additiveShareFromFree_pivot [DecidableEq Party] {S : Finset Party}
    {p₀ p₁ : Party} (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (r : S.erase p₀ → ZMod q) (x : ZMod q)
    (j : Party) :
    additiveShareFromFree S p₁
        (fun k : S.erase p₁ => additiveShareFromFree S p₀ r x k.val) x j =
      additiveShareFromFree S p₀ r x j := by
  have hdef :
      additiveShareFromFree S p₁
          (fun k : S.erase p₁ => additiveShareFromFree S p₀ r x k.val) x j =
        if j ∈ S then
          if j = p₁ then x - ∑ k : S.erase p₁, additiveShareFromFree S p₀ r x k.val
          else additiveShareFromFree S p₀ r x j
        else 0 := by
    by_cases hjS : j ∈ S <;> by_cases hjp1 : j = p₁ <;>
      simp [additiveShareFromFree, hjS, hjp1]
  rw [hdef]
  by_cases hjS : j ∈ S
  · by_cases hjp1 : j = p₁
    · subst hjp1
      simp only [hjS, ↓reduceIte]
      have hsum := sum_additiveShareFromFree hp₀ r x
      rw [← Finset.add_sum_erase S _ hp₁] at hsum
      have her :
          ∑ k : S.erase j, additiveShareFromFree S p₀ r x k.val =
            ∑ k ∈ S.erase j, additiveShareFromFree S p₀ r x k :=
        Finset.sum_attach (S.erase j) (additiveShareFromFree S p₀ r x)
      rw [her]
      linear_combination -hsum
    · simp only [hjS, hjp1, ↓reduceIte]
  · simp only [hjS, ↓reduceIte, additiveShareFromFree, ↓reduceDIte]

private def additiveSharePivotEquiv [DecidableEq Party] {S : Finset Party}
    {p₀ p₁ : Party} (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (x : ZMod q) :
    (S.erase p₀ → ZMod q) ≃ (S.erase p₁ → ZMod q) where
  toFun r k := additiveShareFromFree S p₀ r x k.val
  invFun r' k := additiveShareFromFree S p₁ r' x k.val
  left_inv r := funext fun k => by
    have hkS : k.val ∈ S := Finset.mem_of_mem_erase k.property
    have hkne : k.val ≠ p₀ := (Finset.mem_erase.mp k.property).1
    dsimp only
    rw [additiveShareFromFree_pivot hp₀ hp₁ r x k.val]
    simp only [additiveShareFromFree, hkS, hkne, ↓reduceDIte]
  right_inv r' := funext fun k => by
    have hkS : k.val ∈ S := Finset.mem_of_mem_erase k.property
    have hkne : k.val ≠ p₁ := (Finset.mem_erase.mp k.property).1
    dsimp only
    rw [additiveShareFromFree_pivot hp₁ hp₀ r' x k.val]
    simp only [additiveShareFromFree, hkS, hkne, ↓reduceDIte]

private theorem map_additiveShareFromFree_restrict [DecidableEq Party] [NeZero q]
    {S C : Finset Party} {p₀ h : Party} (hp₀ : p₀ ∈ S) (hhS : h ∈ S) (hhC : h ∉ C)
    (hCS : C ⊆ S) (x : ZMod q) :
    (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map
        (fun r => fun c : C => additiveShareFromFree S p₀ r x c.val) =
      PMF.uniformOfFintype (C → ZMod q) := by
  let incl : C → S.erase h :=
    fun c => ⟨c.val, Finset.mem_erase.mpr ⟨fun heq => hhC (heq ▸ c.property), hCS c.property⟩⟩
  have hinj : Function.Injective incl :=
    fun a b hab => Subtype.ext (congrArg (fun k : S.erase h => k.val) hab)
  rw [← PMF.uniformOfFintype_map_comp hinj]
  relabel_uniform (additiveSharePivotEquiv hp₀ hhS x) with r

private theorem proactiveRefresh_update_eq [DecidableEq Party] {S : Finset Party} {hRef : Party}
    (hhRef : hRef ∈ S) (oldShares : Party → ZMod q) (zOther : Party → Party → ZMod q)
    (zRef : Party → ZMod q) (j : Party) :
    proactiveRefresh S oldShares (Function.update zOther hRef zRef) j =
      oldShares j + zRef j + ∑ i ∈ S.erase hRef, zOther i j := by
  have hfun : (fun i => Function.update zOther hRef zRef i j) =
      Function.update (fun i => zOther i j) hRef (zRef j) := by
    funext i
    by_cases hi : i = hRef <;> simp [hi]
  rw [proactiveRefresh, hfun, Finset.sum_update_of_mem hhRef, ← Finset.erase_eq]
  ring

/-- Real mobile-adversary view distribution across epoch 1 (corrupting `C₁`), the refresh
transition (corrupting `C₁ ∩ C₂`), and epoch 2 (corrupting `C₂`) for `n`-of-`n` additive
zero-sharing proactive share refresh ([CanettiGennaroGoldfederMakriyannisPeled2021], motivated by
[HerzbergJareckiKrawczykYung1995]; tracked in `#18284`) with static `zOther`: dealer `hRef ∈ S`
draws a uniform zero-sharing `additiveShareFromFree S p₀ rRef 0` while all other parties contribute
static sharings `zOther`. If `hRef ∈ C₁ ∩ C₂`, `corruptDealerLeak` also exposes the dealer's full
refresh vector `z_{hRef}`. -/
@[expose] noncomputable def proactiveRefreshView [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ hRef : Party) (zOther : Party → Party → ZMod q) (x : ZMod q) :
    PMF (MobileAdvView Party S C₁ C₂ q) :=
  (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).bind fun r₀ =>
    (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map fun rRef =>
      let oldShares := additiveShareFromFree S p₀ r₀ x
      let zAll := Function.update zOther hRef (additiveShareFromFree S p₀ rRef 0)
      let newShares := proactiveRefresh S oldShares zAll
      { epoch1Shares := fun c => oldShares c.val
        refreshMsgs := fun j => zAll hRef j.val
        corruptDealerLeak := if hRef ∈ C₁ ∩ C₂ then some (fun j : S => zAll hRef j.val) else none
        epoch2Shares := fun c => newShares c.val }

/-- Secret-independent simulator for the two-epoch mobile-adversary view of `n`-of-`n` additive
proactive share refresh when `hRef ∉ C₁ ∩ C₂`: draws independent uniform `v₁ : C₁ → ZMod q` and
`w : C₂ → ZMod q`, sets `refreshMsgs j := w j` on `C₁ ∩ C₂`, `corruptDealerLeak := none`, and
sets `epoch2Shares c` to `v₁ c + w c + ∑ i ∈ S.erase hRef, zOther i c` on `C₁ ∩ C₂` and to `w c`
on `C₂ \ C₁`. -/
@[expose] noncomputable def proactiveRefreshSimView [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (hRef : Party) (zOther : Party → Party → ZMod q) :
    PMF (MobileAdvView Party S C₁ C₂ q) :=
  (PMF.uniformOfFintype (C₁ → ZMod q)).bind fun v₁ =>
    (PMF.uniformOfFintype (C₂ → ZMod q)).map fun w =>
      { epoch1Shares := v₁
        refreshMsgs := fun j => w ⟨j.val, (Finset.mem_inter.mp j.property).2⟩
        corruptDealerLeak := none
        epoch2Shares := fun c =>
          if hc1 : c.val ∈ C₁ then
            v₁ ⟨c.val, hc1⟩ + w c + ∑ i ∈ S.erase hRef, zOther i c.val
          else w c }

/-- Proactive share-refresh mobile-adversary distinguishing game in canonical `Game` form for
`n`-of-`n` additive zero-sharing proactive refresh with static `zOther` (tracked in `#18284`). -/
@[expose] noncomputable def proactiveRefreshGame [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ hRef : Party) (zOther : Party → Party → ZMod q) (x : ZMod q)
    (D : MobileAdvView Party S C₁ C₂ q → Game) : Game :=
  (proactiveRefreshView S C₁ C₂ p₀ hRef zOther x).bind D

private theorem proactiveRefreshView_inner_eq_sim [DecidableEq Party] [NeZero q]
    {S C₁ C₂ : Finset Party} {p₀ hRef h₂ : Party} (hp₀ : p₀ ∈ S) (hhRef : hRef ∈ S)
    (hhRefC : hRef ∉ C₁ ∩ C₂) (hC₂ : C₂ ⊆ S) (hh₂S : h₂ ∈ S) (hh₂C : h₂ ∉ C₂)
    (zOther : Party → Party → ZMod q) (oldShares : Party → ZMod q) :
    (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map (fun rRef =>
      let zAll := Function.update zOther hRef (additiveShareFromFree S p₀ rRef 0)
      let newShares := proactiveRefresh S oldShares zAll
      ({ epoch1Shares := fun c => oldShares c.val
         refreshMsgs := fun j => zAll hRef j.val
         corruptDealerLeak :=
           if hRef ∈ C₁ ∩ C₂ then some (fun j : S => zAll hRef j.val) else none
         epoch2Shares := fun c => newShares c.val } : MobileAdvView Party S C₁ C₂ q)) =
      (PMF.uniformOfFintype (C₂ → ZMod q)).map (fun w =>
        { epoch1Shares := fun c => oldShares c.val
          refreshMsgs := fun j => w ⟨j.val, (Finset.mem_inter.mp j.property).2⟩
          corruptDealerLeak := none
          epoch2Shares := fun c =>
            if _ : c.val ∈ C₁ then
              oldShares c.val + w c + ∑ i ∈ S.erase hRef, zOther i c.val
            else w c }) := by
  let mkView : (C₂ → ZMod q) → MobileAdvView Party S C₁ C₂ q := fun w =>
    { epoch1Shares := fun c => oldShares c.val
      refreshMsgs := fun j => w ⟨j.val, (Finset.mem_inter.mp j.property).2⟩
      corruptDealerLeak := none
      epoch2Shares := fun c =>
        if _ : c.val ∈ C₁ then
          oldShares c.val + w c + ∑ i ∈ S.erase hRef, zOther i c.val
        else w c }
  let shift : C₂ → ZMod q := fun c =>
    if c.val ∈ C₁ then 0 else oldShares c.val + ∑ i ∈ S.erase hRef, zOther i c.val
  have hcongr :
      (fun rRef : S.erase p₀ → ZMod q =>
        let zAll := Function.update zOther hRef (additiveShareFromFree S p₀ rRef 0)
        let newShares := proactiveRefresh S oldShares zAll
        ({ epoch1Shares := fun c => oldShares c.val
           refreshMsgs := fun j => zAll hRef j.val
           corruptDealerLeak :=
             if hRef ∈ C₁ ∩ C₂ then some (fun j : S => zAll hRef j.val) else none
           epoch2Shares := fun c => newShares c.val } : MobileAdvView Party S C₁ C₂ q)) =
        mkView ∘ (fun u : C₂ → ZMod q => shift + u) ∘
          (fun rRef : S.erase p₀ → ZMod q => fun c : C₂ =>
            additiveShareFromFree S p₀ rRef 0 c.val) := by
    funext rRef
    refine MobileAdvView.ext rfl ?_ ?_ ?_
    · funext j
      simp [mkView, shift, (Finset.mem_inter.mp j.property).1]
    · simp [mkView, hhRefC]
    · funext c
      simp only [Function.comp_apply, mkView, shift, Pi.add_apply, proactiveRefresh_update_eq hhRef]
      split_ifs <;> ring
  rw [hcongr, ← PMF.map_comp, ← PMF.map_comp,
    map_additiveShareFromFree_restrict hp₀ hh₂S hh₂C hC₂ 0,
    PMF.uniformOfFintype_map_add_left shift]

/-- Fixed-instance exact-PMF step toward simulation of the mobile-adversary view across refresh
epochs for `n`-of-`n` additive zero-sharing proactive refresh with static `zOther` (as in
[CanettiGennaroGoldfederMakriyannisPeled2021], motivated by [HerzbergJareckiKrawczykYung1995];
tracked in `#18284`): for ANY strict subsets `C₁ ⊊ S` and `C₂ ⊊ S`—even when `C₁ ∪ C₂ = S` covers
every committee member and transition messages `refreshMsgs` on `C₁ ∩ C₂` are exposed—as long as
`hRef ∈ S` satisfies `hRef ∉ C₁ ∩ C₂`, `proactiveRefreshView` equals the secret-independent
simulator `proactiveRefreshSimView` (full adaptive/UC/PPT realization remains open in `#18284`). -/
theorem proactiveRefreshView_eq_sim [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ hRef h₁ h₂ : Party} (hp₀ : p₀ ∈ S) (hhRef : hRef ∈ S)
    (hhRefC : hRef ∉ C₁ ∩ C₂)
    (hC₁ : C₁ ⊆ S) (hh₁S : h₁ ∈ S) (hh₁C : h₁ ∉ C₁)
    (hC₂ : C₂ ⊆ S) (hh₂S : h₂ ∈ S) (hh₂C : h₂ ∉ C₂)
    (zOther : Party → Party → ZMod q) (x : ZMod q) :
    proactiveRefreshView S C₁ C₂ p₀ hRef zOther x =
      proactiveRefreshSimView S C₁ C₂ hRef zOther := by
  rw [proactiveRefreshView, proactiveRefreshSimView]
  simp_rw [proactiveRefreshView_inner_eq_sim hp₀ hhRef hhRefC hC₂ hh₂S hh₂C zOther]
  rw [← map_additiveShareFromFree_restrict hp₀ hh₁S hh₁C hC₁ x, PMF.bind_map]
  rfl

/-- Fixed-instance exact-PMF step toward proactive share-refresh security against a mobile adversary
for `n`-of-`n` additive zero-sharing proactive refresh with static `zOther` (as in
[CanettiGennaroGoldfederMakriyannisPeled2021], motivated by [HerzbergJareckiKrawczykYung1995];
tracked in `#18284`): for ANY strict corrupt coalitions `C₁ ⊊ S` and `C₂ ⊊ S` (even when
`C₁ ∪ C₂ = S`), with transition messages `refreshMsgs` on `C₁ ∩ C₂` exposed and
`hRef ∉ C₁ ∩ C₂`, `Game.advantage` between any two secrets `x₀, x₁` is `0` (full adaptive/UC/PPT
realization remains open in `#18284`). -/
theorem advantage_proactiveRefreshGame_eq_zero [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ hRef h₁ h₂ : Party} (hp₀ : p₀ ∈ S) (hhRef : hRef ∈ S)
    (hhRefC : hRef ∉ C₁ ∩ C₂)
    (hC₁ : C₁ ⊆ S) (hh₁S : h₁ ∈ S) (hh₁C : h₁ ∉ C₁)
    (hC₂ : C₂ ⊆ S) (hh₂S : h₂ ∈ S) (hh₂C : h₂ ∉ C₂)
    (zOther : Party → Party → ZMod q)
    (x₀ x₁ : ZMod q) (D : MobileAdvView Party S C₁ C₂ q → Game) :
    Game.advantage
      (proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₀ D)
      (proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₁ D) = 0 := by
  rw [proactiveRefreshGame, proactiveRefreshGame,
    proactiveRefreshView_eq_sim S C₁ C₂ hp₀ hhRef hhRefC hC₁ hh₁S hh₁C hC₂ hh₂S hh₂C zOther x₀,
    proactiveRefreshView_eq_sim S C₁ C₂ hp₀ hhRef hhRefC hC₁ hh₁S hh₁C hC₂ hh₂S hh₂C zOther x₁]
  exact Game.advantage_self _

/-- Deterministic mobile-adversary secret recovery when the refreshing dealer `hRef` lies in
`C₁ ∩ C₂` (exposing `corruptDealerLeak = some zH`) and `S ⊆ C₁ ∪ C₂`: reads `epoch1Shares j` for
`j ∈ C₁` and subtracts `zH j + ∑ i ∈ S.erase hRef, zOther i j` from `epoch2Shares j` for
`j ∈ S \ C₁`. -/
@[expose] def corruptDealerRecoverSk [DecidableEq Party] (S C₁ C₂ : Finset Party) (hRef : Party)
    (zOther : Party → Party → ZMod q) (hcov : S ⊆ C₁ ∪ C₂)
    (v : MobileAdvView Party S C₁ C₂ q) : ZMod q :=
  match v.corruptDealerLeak with
  | none => 0
  | some zH =>
      ∑ j : S,
        if hj1 : j.val ∈ C₁ then v.epoch1Shares ⟨j.val, hj1⟩
        else
          v.epoch2Shares ⟨j.val, (Finset.mem_union.mp (hcov j.property)).resolve_left hj1⟩ -
            zH j - ∑ i ∈ S.erase hRef, zOther i j.val

/-- Exact algebraic secret recovery by `corruptDealerRecoverSk` whenever `hRef ∈ C₁ ∩ C₂` and
`S ⊆ C₁ ∪ C₂`. -/
theorem corruptDealerRecoverSk_eq_secret [DecidableEq Party] (S C₁ C₂ : Finset Party)
    {hRef : Party} (hhRef : hRef ∈ S) (hhRefC : hRef ∈ C₁ ∩ C₂)
    (zOther : Party → Party → ZMod q) (hcov : S ⊆ C₁ ∪ C₂)
    (oldShares zRef : Party → ZMod q) :
    let zAll := Function.update zOther hRef zRef
    let newShares := proactiveRefresh S oldShares zAll
    corruptDealerRecoverSk S C₁ C₂ hRef zOther hcov
        { epoch1Shares := fun c => oldShares c.val
          refreshMsgs := fun j => zAll hRef j.val
          corruptDealerLeak := if hRef ∈ C₁ ∩ C₂ then some (fun j : S => zAll hRef j.val) else none
          epoch2Shares := fun c => newShares c.val } =
      ∑ j ∈ S, oldShares j := by
  intro zAll newShares
  simp only [corruptDealerRecoverSk, hhRefC, ↓reduceIte]
  rw [← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj1 : j.val ∈ C₁
  · simp only [hj1, ↓reduceDIte]
  · simp only [hj1, ↓reduceDIte, newShares, zAll, proactiveRefresh_update_eq hhRef,
      Function.update_self]
    ring

/-- Checked corrupt-dealer proactive-refresh attack witness (`hRef ∈ C₁ ∩ C₂`,
`Game.advantage = 1`): when the refreshing dealer `hRef` remains corrupted across the transition
(`hRef ∈ C₁ ∩ C₂`) and `S ⊆ C₁ ∪ C₂`, `corruptDealerRecoverSk` distinguishes any `x₀ ≠ x₁` with
exact `Game.advantage = 1`, validating why `hRef ∉ C₁ ∩ C₂` is necessary in
`advantage_proactiveRefreshGame_eq_zero`. -/
theorem advantage_corruptRefreshDealer_eq_one [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ hRef : Party} (hp₀ : p₀ ∈ S) (hhRef : hRef ∈ S)
    (hhRefC : hRef ∈ C₁ ∩ C₂) (zOther : Party → Party → ZMod q) (hcov : S ⊆ C₁ ∪ C₂)
    {x₀ x₁ : ZMod q} (hne : x₀ ≠ x₁) :
    let D : MobileAdvView Party S C₁ C₂ q → Game :=
      fun v => PMF.pure (decide (corruptDealerRecoverSk S C₁ C₂ hRef zOther hcov v = x₀))
    Game.advantage
      (proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₀ D)
      (proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₁ D) = 1 := by
  intro D
  have hval (x : ZMod q) :
      proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x D = PMF.pure (decide (x = x₀)) := by
    rw [proactiveRefreshGame, proactiveRefreshView, PMF.bind_bind]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure (decide (x = x₀))) fun r₀ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [PMF.bind_map]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure (decide (x = x₀))) fun rRef _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [D, Function.comp_apply,
      corruptDealerRecoverSk_eq_secret S C₁ C₂ hhRef hhRefC zOther hcov,
      sum_additiveShareFromFree hp₀]
  have h0 : proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₀ D = PMF.pure true := by
    rw [hval x₀, decide_eq_true rfl]
  have h1 : proactiveRefreshGame S C₁ C₂ p₀ hRef zOther x₁ D = PMF.pure false := by
    rw [hval x₁, decide_eq_false hne.symm]
  simp only [h0, h1, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- Stale-refresh mobile-adversary view when refresh is omitted (`z = 0`, so
`newShares = oldShares`, `refreshMsgs = 0`, and `corruptDealerLeak = none`). -/
@[expose] noncomputable def staleRefreshView [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ : Party) (x : ZMod q) :
    PMF (MobileAdvView Party S C₁ C₂ q) :=
  (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).map fun r₀ =>
    let shares := additiveShareFromFree S p₀ r₀ x
    { epoch1Shares := fun c => shares c.val
      refreshMsgs := fun _ => 0
      corruptDealerLeak := none
      epoch2Shares := fun c => shares c.val }

/-- Stale-refresh mobile-adversary distinguishing game. -/
@[expose] noncomputable def staleRefreshGame [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ : Party) (x : ZMod q)
    (D : MobileAdvView Party S C₁ C₂ q → Game) : Game :=
  (staleRefreshView S C₁ C₂ p₀ x).bind D

/-- Stale-refresh mobile-adversary key-recovery game over uniform secret key `x ← U(ZMod q)`. -/
@[expose] noncomputable def staleRefreshKeyRecoveryGame [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) (p₀ : Party)
    (A : MobileAdvView Party S C₁ C₂ q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (staleRefreshView S C₁ C₂ p₀ x).bind fun v =>
      (A v).map fun x' => decide (x' = x)

/-- Deterministic mobile-adversary secret recovery when refresh is omitted and `S ⊆ C₁ ∪ C₂`: sums
each party's share from `epoch1Shares` (if in `C₁`) or `epoch2Shares` (otherwise, in `C₂`). -/
@[expose] def staleRefreshRecoverSk [DecidableEq Party] (S C₁ C₂ : Finset Party)
    (hcov : S ⊆ C₁ ∪ C₂) (v : MobileAdvView Party S C₁ C₂ q) : ZMod q :=
  ∑ j : S,
    if hj1 : j.val ∈ C₁ then v.epoch1Shares ⟨j.val, hj1⟩
    else v.epoch2Shares ⟨j.val, (Finset.mem_union.mp (hcov j.property)).resolve_left hj1⟩

/-- Exact algebraic secret recovery by `staleRefreshRecoverSk` whenever epoch 1 and epoch 2 carry
identical shares summing to `x`. -/
theorem staleRefreshRecoverSk_eq_secret [DecidableEq Party] (S C₁ C₂ : Finset Party)
    (hcov : S ⊆ C₁ ∪ C₂) (shares : Party → ZMod q)
    (rMsgs : (C₁ ∩ C₂ : Finset Party) → ZMod q) (leak : Option (S → ZMod q)) :
    staleRefreshRecoverSk S C₁ C₂ hcov
        { epoch1Shares := fun c => shares c.val
          refreshMsgs := rMsgs
          corruptDealerLeak := leak
          epoch2Shares := fun c => shares c.val } =
      ∑ j ∈ S, shares j := by
  rw [staleRefreshRecoverSk, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj1 : j.val ∈ C₁ <;> simp [hj1]

/-- Checked stale-refresh mobile-adversary distinguishing witness (`Game.advantage = 1`): when
refresh is omitted (`z = 0`) and `S ⊆ C₁ ∪ C₂`, comparing `staleRefreshRecoverSk` to `x₀`
distinguishes any `x₀ ≠ x₁` with exact `Game.advantage = 1`. -/
theorem advantage_staleRefreshDistinguish_eq_one [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ : Party} (hp₀ : p₀ ∈ S) (hcov : S ⊆ C₁ ∪ C₂)
    {x₀ x₁ : ZMod q} (hne : x₀ ≠ x₁) :
    let D : MobileAdvView Party S C₁ C₂ q → Game :=
      fun v => PMF.pure (decide (staleRefreshRecoverSk S C₁ C₂ hcov v = x₀))
    Game.advantage (staleRefreshGame S C₁ C₂ p₀ x₀ D) (staleRefreshGame S C₁ C₂ p₀ x₁ D) = 1 := by
  intro D
  have h0 : staleRefreshGame S C₁ C₂ p₀ x₀ D = PMF.pure true := by
    rw [staleRefreshGame, staleRefreshView, PMF.bind_map]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r₀ _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [D, Function.comp_apply, staleRefreshRecoverSk_eq_secret,
      sum_additiveShareFromFree hp₀, decide_true]
  have h1 : staleRefreshGame S C₁ C₂ p₀ x₁ D = PMF.pure false := by
    rw [staleRefreshGame, staleRefreshView, PMF.bind_map]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r₀ _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [D, Function.comp_apply, staleRefreshRecoverSk_eq_secret,
      sum_additiveShareFromFree hp₀, decide_eq_false hne.symm]
  simp only [h0, h1, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- Checked stale-refresh mobile-adversary key-recovery witness (`Game.advantage = 1`): when refresh
is omitted (`z = 0`) and `S ⊆ C₁ ∪ C₂`, `staleRefreshRecoverSk` recovers a uniform secret key
`x ← U(ZMod q)` with exact `Game.advantage = 1`. -/
theorem advantage_staleRefreshKeyRecovery_eq_one [DecidableEq Party] [NeZero q]
    (S C₁ C₂ : Finset Party) {p₀ : Party} (hp₀ : p₀ ∈ S) (hcov : S ⊆ C₁ ∪ C₂) :
    Game.advantage
      (staleRefreshKeyRecoveryGame (q := q) S C₁ C₂ p₀ (fun v =>
        PMF.pure (staleRefreshRecoverSk S C₁ C₂ hcov v)))
      (PMF.pure false) = 1 := by
  have hgame :
      staleRefreshKeyRecoveryGame (q := q) S C₁ C₂ p₀
          (fun v => PMF.pure (staleRefreshRecoverSk S C₁ C₂ hcov v)) =
        PMF.pure true := by
    rw [staleRefreshKeyRecoveryGame]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    rw [staleRefreshView, PMF.bind_map]
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r₀ _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [Function.comp_apply, PMF.pure_map, staleRefreshRecoverSk_eq_secret,
      sum_additiveShareFromFree hp₀, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end ProactiveRefresh

/-! ### 4. Checked Presignature-Reuse Key-Recovery Attack Witness (`Game.advantage = 1`) -/

section PresigReuseAttack

variable {q : ℕ} {Party : Type*} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Deterministic attacker recovering the aggregate inverse nonce `k = (s₁ - s₂) * (m₁ - m₂)⁻¹`
from two signatures `(r, s₁)` and `(r, s₂)` produced under a reused presignature on `m₁ ≠ m₂`. -/
@[expose] def presigReuseRecoverInvNonce (m₁ m₂ s₁ s₂ : ZMod q) : ZMod q :=
  (s₁ - s₂) * (m₁ - m₂)⁻¹

/-- Deterministic attacker recovering the effective ECDSA nonce
`k_eff = k⁻¹ = (m₁ - m₂) * (s₁ - s₂)⁻¹` from two signatures `(r, s₁)` and `(r, s₂)` under a reused
presignature on `m₁ ≠ m₂`. -/
@[expose] def presigReuseRecoverEffNonce (m₁ m₂ s₁ s₂ : ZMod q) : ZMod q :=
  (m₁ - m₂) * (s₁ - s₂)⁻¹

/-- Deterministic attacker recovering the aggregate secret key `x = r⁻¹ * (s₁ * k⁻¹ - m₁)` from two
threshold ECDSA signatures `(r, s₁)` and `(r, s₂)` produced under the SAME presignature on two
distinct messages `m₁ ≠ m₂`. -/
@[expose] def presigReuseRecoverSk (m₁ m₂ r s₁ s₂ : ZMod q) : ZMod q :=
  r⁻¹ * (s₁ * (presigReuseRecoverInvNonce m₁ m₂ s₁ s₂)⁻¹ - m₁)

/-- Reusing the same threshold presignature across distinct messages `m₁ ≠ m₂` with `∑ k_i ≠ 0`
automatically forces distinct signature scalars `s₁ ≠ s₂`. -/
theorem presigReuse_s_ne [Fact q.Prime] [DecidableEq Party] (S : Finset Party) (g : G)
    (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    (thresholdECDSASign S g rx xShare sec mta m₁).2 ≠
      (thresholdECDSASign S g rx xShare sec mta m₂).2 := by
  rw [thresholdECDSASign_snd S g rx xShare sec mta m₁ hσ,
    thresholdECDSASign_snd S g rx xShare sec mta m₂ hσ]
  intro heq
  have hsub : (∑ i ∈ S, sec.kShare i) * (m₁ - m₂) = 0 := by linear_combination heq
  exact (mul_ne_zero hk (sub_ne_zero.mpr hm)) hsub

/-- Exact recovery of the aggregate inverse nonce `k = ∑ k_i` from presignature reuse across
`m₁ ≠ m₂`. -/
theorem presigReuseRecoverInvNonce_eq [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    presigReuseRecoverInvNonce m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 =
      ∑ i ∈ S, sec.kShare i := by
  rw [presigReuseRecoverInvNonce, thresholdECDSASign_snd S g rx xShare sec mta m₁ hσ,
    thresholdECDSASign_snd S g rx xShare sec mta m₂ hσ]
  have hdiff :
      (∑ i ∈ S, sec.kShare i) *
          (m₁ + (presignBuild S g rx xShare sec mta).pub.r * (∑ i ∈ S, xShare i)) -
        (∑ i ∈ S, sec.kShare i) *
          (m₂ + (presignBuild S g rx xShare sec mta).pub.r * (∑ i ∈ S, xShare i)) =
        (∑ i ∈ S, sec.kShare i) * (m₁ - m₂) := by
    ring
  rw [hdiff, mul_inv_cancel_right₀ (sub_ne_zero.mpr hm)]

/-- Exact recovery of the effective ECDSA nonce `k_eff = (∑ k_i)⁻¹` from presignature reuse across
`m₁ ≠ m₂` whenever `∑ k_i ≠ 0`. -/
theorem presigReuseRecoverEffNonce_eq [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    presigReuseRecoverEffNonce m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 =
      (∑ i ∈ S, sec.kShare i)⁻¹ := by
  have hsne : (thresholdECDSASign S g rx xShare sec mta m₁).2 -
      (thresholdECDSASign S g rx xShare sec mta m₂).2 ≠ 0 :=
    sub_ne_zero.mpr (presigReuse_s_ne S g rx xShare sec mta hm hk hσ)
  have hdiff :
      (thresholdECDSASign S g rx xShare sec mta m₁).2 -
        (thresholdECDSASign S g rx xShare sec mta m₂).2 =
      (∑ i ∈ S, sec.kShare i) * (m₁ - m₂) := by
    rw [thresholdECDSASign_snd S g rx xShare sec mta m₁ hσ,
      thresholdECDSASign_snd S g rx xShare sec mta m₂ hσ]
    ring
  rw [presigReuseRecoverEffNonce]
  field_simp [hsne, hk]
  linear_combination -hdiff

/-- **Exact secret-key recovery from presignature reuse**: given two threshold ECDSA signatures
`(r, s₁)` and `(r, s₂)` under the same presignature on `m₁ ≠ m₂` with `r ≠ 0` and `∑ k_i ≠ 0`,
`presigReuseRecoverSk` recovers the exact aggregate secret key `∑ i ∈ S, xShare i`. -/
theorem presigReuseRecoverSk_eq_secretKey [Fact q.Prime] [DecidableEq Party] (S : Finset Party)
    (g : G) (rx : G → ZMod q) (xShare : Party → ZMod q) (sec : PresignSecrets Party q)
    (mta : PresignMtATranscript Party q) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0)
    (hr : (thresholdECDSASign S g rx xShare sec mta m₁).1 ≠ 0)
    (hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare) :
    presigReuseRecoverSk m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).1
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 =
      ∑ i ∈ S, xShare i := by
  rw [presigReuseRecoverSk, presigReuseRecoverInvNonce_eq S g rx xShare sec mta hm hσ,
    thresholdECDSASign_snd S g rx xShare sec mta m₁ hσ]
  change (presignBuild S g rx xShare sec mta).pub.r⁻¹ * _ = _
  have hr' : (presignBuild S g rx xShare sec mta).pub.r ≠ 0 := hr
  field_simp [hk, hr']
  ring

/-- Presignature-reuse key-recovery game: samples a uniform secret key `x ← U(ZMod q)` and uniform
additive shares `xShare` over `S`, signs two messages `m₁, m₂` using the SAME presignature secrets
`sec` and `MtA` masks, gives `(m₁, m₂, sig₁, sig₂)` to adversary `A`, and outputs `true` iff `A`
recovers `x`. -/
@[expose] noncomputable def presigReuseKeyRecoveryGame [NeZero q] [DecidableEq Party]
    (S : Finset Party) (p₀ : Party) (g : G) (rx : G → ZMod q) (sec : PresignSecrets Party q)
    (deltaMasks sigmaMasks : Party → Party → ZMod q) (m₁ m₂ : ZMod q)
    (A : ZMod q → ZMod q → ZMod q × ZMod q → ZMod q × ZMod q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype (S.erase p₀ → ZMod q)).bind fun r_x =>
      let xShare := additiveShareFromFree S p₀ r_x x
      let mta : PresignMtATranscript Party q :=
        ⟨idealMtAMatrix sec.kShare sec.gammaShare deltaMasks,
          idealMtAMatrix sec.kShare xShare sigmaMasks⟩
      let sig₁ := thresholdECDSASign S g rx xShare sec mta m₁
      let sig₂ := thresholdECDSASign S g rx xShare sec mta m₂
      (A m₁ m₂ sig₁ sig₂).map fun x' => decide (x' = x)

/-- Checked presignature-reuse key-recovery attack witness (`Game.advantage = 1`): fixed-instance
exact-PMF witness showing that when a threshold presignature is reused across any two distinct
messages `m₁ ≠ m₂` (with `∑ k_i ≠ 0`, `∑ γ_i ≠ 0`, and `rx (k⁻¹ • g) ≠ 0`), `presigReuseRecoverSk`
recovers the uniform secret key `x` with exact `Game.advantage = 1`. -/
theorem advantage_presigReuseKeyRecoveryGame_eq_one [Fact q.Prime] [DecidableEq Party]
    (S : Finset Party) {p₀ : Party} (hp₀ : p₀ ∈ S) (g : G) (rx : G → ZMod q)
    (sec : PresignSecrets Party q) (deltaMasks sigmaMasks : Party → Party → ZMod q)
    {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂)
    (hk : ∑ i ∈ S, sec.kShare i ≠ 0) (hγ : ∑ i ∈ S, sec.gammaShare i ≠ 0)
    (hr : rx ((∑ i ∈ S, sec.kShare i)⁻¹ • g) ≠ 0) :
    Game.advantage
      (presigReuseKeyRecoveryGame S p₀ g rx sec deltaMasks sigmaMasks m₁ m₂
        (fun m₁ m₂ sig₁ sig₂ => PMF.pure (presigReuseRecoverSk m₁ m₂ sig₁.1 sig₁.2 sig₂.2)))
      (PMF.pure false) = 1 := by
  have hgame :
      presigReuseKeyRecoveryGame S p₀ g rx sec deltaMasks sigmaMasks m₁ m₂
          (fun m₁ m₂ sig₁ sig₂ => PMF.pure (presigReuseRecoverSk m₁ m₂ sig₁.1 sig₁.2 sig₂.2)) =
        PMF.pure true := by
    unfold presigReuseKeyRecoveryGame
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r_x _ => ?_).trans
      (PMF.bind_const _ _)
    let xShare := additiveShareFromFree S p₀ r_x x
    let mta : PresignMtATranscript Party q :=
      ⟨idealMtAMatrix sec.kShare sec.gammaShare deltaMasks,
        idealMtAMatrix sec.kShare xShare sigmaMasks⟩
    have hδ : mta.deltaMtA.ValidOn S sec.kShare sec.gammaShare :=
      idealMtAMatrix_validOn S sec.kShare sec.gammaShare deltaMasks
    have hσ : mta.sigmaMtA.ValidOn S sec.kShare xShare :=
      idealMtAMatrix_validOn S sec.kShare xShare sigmaMasks
    have hr1 : (thresholdECDSASign S g rx xShare sec mta m₁).1 ≠ 0 := by
      change rx (presignBuild S g rx xShare sec mta).pub.noncePoint ≠ 0
      rwa [presignBuild_noncePoint S g rx xShare sec mta hk hγ hδ]
    have hrec := presigReuseRecoverSk_eq_secretKey S g rx xShare sec mta hm hk hr1 hσ
    rw [sum_additiveShareFromFree hp₀] at hrec
    dsimp only
    rw [PMF.pure_map]
    change PMF.pure (decide (presigReuseRecoverSk m₁ m₂
        (thresholdECDSASign S g rx xShare sec mta m₁).1
        (thresholdECDSASign S g rx xShare sec mta m₁).2
        (thresholdECDSASign S g rx xShare sec mta m₂).2 = x)) = PMF.pure true
    rw [hrec]
    simp only [decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end PresigReuseAttack

/-! ### 5. Boundary and Non-Vacuity Checks -/

section BoundaryChecks

/-- Non-vacuity check (`q = 11`, `Fin 3`): `thresholdECDSASign` produces a concrete signature
`(r, s)` with `r ≠ 0`, `s ≠ 0`, and `ecdsaVerify = true`. -/
private example :
    let xShares : Fin 3 → ZMod 11 := ![2, 3, 4]
    let kShares : Fin 3 → ZMod 11 := ![1, 2, 4]
    let gShares : Fin 3 → ZMod 11 := ![3, 1, 2]
    let sec : PresignSecrets (Fin 3) 11 := ⟨kShares, gShares⟩
    let mta : PresignMtATranscript (Fin 3) 11 :=
      ⟨idealMtAMatrix kShares gShares (fun _ _ => 1),
        idealMtAMatrix kShares xShares (fun _ _ => 2)⟩
    let xUnit : (ZMod 11)ˣ := ⟨9, 5, by decide, by decide⟩
    let sig := thresholdECDSASign Finset.univ (1 : ZMod 11) id xShares sec mta 3
    sig.1 ≠ 0 ∧ sig.2 ≠ 0 ∧
      ecdsaVerify (1 : ZMod 11) id (ecdsaPublicKey (1 : ZMod 11) xUnit) 3 sig = true := by
  intro xShares kShares gShares sec mta xUnit sig
  have hx : ∑ i ∈ (Finset.univ : Finset (Fin 3)), xShares i = (xUnit : ZMod 11) := by decide
  have hk : ∑ i ∈ (Finset.univ : Finset (Fin 3)), sec.kShare i ≠ 0 := by decide
  have hγ : ∑ i ∈ (Finset.univ : Finset (Fin 3)), sec.gammaShare i ≠ 0 := by decide
  have hksum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), sec.kShare i = 7 := by decide
  have h78 : (7 : ZMod 11) * 8 = 1 := by decide
  have h80 : (8 : ZMod 11) ≠ 0 := by decide
  have hs0 : (7 : ZMod 11) * (3 + 8 * 9) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hδ := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) kShares gShares (fun _ _ => 1)
  have hσ := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) kShares xShares (fun _ _ => 2)
  have heq : sig = ecdsaSign (1 : ZMod 11) id xUnit
      (Units.mk0 (∑ i ∈ (Finset.univ : Finset (Fin 3)), sec.kShare i) hk)⁻¹ 3 :=
    thresholdECDSASign_eq_ecdsaSign Finset.univ (1 : ZMod 11) id xShares hx sec mta 3 hk hγ hδ hσ
  have hinv7 : ((7 : ZMod 11)⁻¹) = 8 := inv_eq_of_mul_eq_one_right h78
  have hr : sig.1 ≠ 0 := by
    simpa only [heq, ecdsaSign, id_eq, smul_eq_mul, mul_one, Units.val_inv_eq_inv_val,
      Units.val_mk0, hksum, hinv7] using h80
  have hs : sig.2 ≠ 0 := by
    have hinv8 : ((8 : ZMod 11)⁻¹) = 7 := inv_eq_of_mul_eq_one_left h78
    simpa only [heq, ecdsaSign, id_eq, smul_eq_mul, mul_one, Units.val_inv_eq_inv_val,
      Units.val_mk0, hksum, hinv7, hinv8, xUnit] using hs0
  exact ⟨hr, hs, thresholdECDSASign_correct Finset.univ (1 : ZMod 11) one_ne_zero id xShares hx
    sec mta 3 hk hγ hδ hσ hr hs⟩

/-- Non-injective 2-to-1 `rxSq` boundary check (`q = 11`): `a ↦ a ^ 2` is non-injective yet has
fiber size `≤ 2` at `rTarget = 4`, yielding `Game.advantage ≤ 2 / 11 < 1` via
`advantage_rerandRxTargetGame_le`. -/
private example :
    let rxSq : ZMod 11 → ZMod 11 := fun a => a ^ 2
    (¬ Function.Injective fun a : ZMod 11 => rxSq (a • (1 : ZMod 11))) ∧
    (Game.advantage (rerandRxTargetGame (1 : ZMod 11) rxSq ((8 : ZMod 11) • (1 : ZMod 11)) 4)
      (PMF.pure false) ≤ 2 / (11 : ℝ≥0)) ∧
    ((2 : ℝ≥0) / (11 : ℝ≥0) < 1) := by
  intro rxSq
  have hsq1 : rxSq ((1 : ZMod 11) • 1) = rxSq ((-1 : ZMod 11) • 1) := by decide
  have hne1 : (1 : ZMod 11) ≠ -1 := by decide
  have hfiber : (Finset.univ.filter fun a : ZMod 11 => rxSq (a • (1 : ZMod 11)) = 4).card ≤ 2 := by
    decide
  refine ⟨fun hinj => hne1 (hinj hsq1),
    by simpa only [Nat.cast_ofNat] using
      advantage_rerandRxTargetGame_le (1 : ZMod 11) rxSq 8 4 hfiber, ?_⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  linarith

/-- Wraparound `k = 4` boundary check (`q = 5`, modeled on `E(𝔽_7)` of prime order `5` where all 4
nonzero points have `x mod 5 = 1`): `Game.advantage = 4 / 5`, refuting an unqualified `2 / q` bound
while matching the generalized fiber bound `4 / 5` of `advantage_rerandRxTargetGame_le`. -/
private example :
    let rxWrap : ZMod 5 → ZMod 5 := fun a => if a = 0 then 0 else 1
    (Game.advantage (rerandRxTargetGame (1 : ZMod 5) rxWrap ((3 : ZMod 5) • (1 : ZMod 5)) 1)
      (PMF.pure false) = 4 / (5 : ℝ≥0)) ∧
    ¬ (Game.advantage (rerandRxTargetGame (1 : ZMod 5) rxWrap ((3 : ZMod 5) • (1 : ZMod 5)) 1)
      (PMF.pure false) ≤ 2 / (5 : ℝ≥0)) ∧
    (Game.advantage (rerandRxTargetGame (1 : ZMod 5) rxWrap ((3 : ZMod 5) • (1 : ZMod 5)) 1)
      (PMF.pure false) ≤ 4 / (5 : ℝ≥0)) := by
  intro rxWrap
  have hfiber : (Finset.univ.filter fun a : ZMod 5 => rxWrap (a • (1 : ZMod 5)) = 1).card ≤ 4 := by
    decide
  have hprob : Game.succProbability
      (rerandRxTargetGame (1 : ZMod 5) rxWrap ((3 : ZMod 5) • (1 : ZMod 5)) 1) = 4 / (5 : ℝ≥0) := by
    rw [Game.succProbability, rerandRxTargetGame, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ZMod.card, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun a : ZMod 5 =>
        true = decide (rxWrap ((3 : ZMod 5) • 1 + a • 1) = 1)).card = 4 := by decide
    rw [hcard, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, div_eq_mul_inv]
    rfl
  have hadv : Game.advantage
      (rerandRxTargetGame (1 : ZMod 5) rxWrap ((3 : ZMod 5) • (1 : ZMod 5)) 1)
      (PMF.pure false) = 4 / (5 : ℝ≥0) := by
    rw [Game.advantage_pure_false, hprob]
  refine ⟨hadv, ?_, by simpa only [Nat.cast_ofNat] using
    advantage_rerandRxTargetGame_le (1 : ZMod 5) rxWrap 3 1 hfiber⟩
  rw [hadv, ← NNReal.coe_le_coe]
  push_cast
  linarith

/-- Covering mobile-adversary boundary check (`Fin 3`, `C₁ = {0, 1}`, `C₂ = {1, 2}`): even when
`C₁ ∪ C₂ = Finset.univ`, an honest dealer `hRef = 2 ∉ C₁ ∩ C₂` yields `Game.advantage = 0`,
whereas a persistently corrupted dealer `hRef = 1 ∈ C₁ ∩ C₂` allows recovery with
`Game.advantage = 1`. -/
private example
    (D : MobileAdvView (Fin 3) Finset.univ ({0, 1} : Finset (Fin 3))
      ({1, 2} : Finset (Fin 3)) 11 → Game) :
    let S : Finset (Fin 3) := Finset.univ
    let C₁ : Finset (Fin 3) := {0, 1}
    let C₂ : Finset (Fin 3) := {1, 2}
    let zOther : Fin 3 → Fin 3 → ZMod 11 := fun _ _ => 0
    have hcov : S ⊆ C₁ ∪ C₂ := by decide
    let D_corrupt : MobileAdvView (Fin 3) S C₁ C₂ 11 → Game :=
      fun v => PMF.pure (decide (corruptDealerRecoverSk S C₁ C₂ (1 : Fin 3) zOther hcov v = 2))
    (C₁ ∪ C₂ = S) ∧
    (Game.advantage
      (proactiveRefreshGame S C₁ C₂ (0 : Fin 3) (2 : Fin 3) zOther (2 : ZMod 11) D)
      (proactiveRefreshGame S C₁ C₂ (0 : Fin 3) (2 : Fin 3) zOther (9 : ZMod 11) D) = 0) ∧
    (Game.advantage
      (proactiveRefreshGame S C₁ C₂ (0 : Fin 3) (1 : Fin 3) zOther (2 : ZMod 11) D_corrupt)
      (proactiveRefreshGame S C₁ C₂ (0 : Fin 3) (1 : Fin 3) zOther (9 : ZMod 11) D_corrupt) =
        1) := by
  intro S C₁ C₂ zOther hcov D_corrupt
  exact ⟨by decide,
    advantage_proactiveRefreshGame_eq_zero S C₁ C₂ (Finset.mem_univ 0) (Finset.mem_univ 2)
      (by decide) (Finset.subset_univ C₁) (Finset.mem_univ 2) (by decide)
      (Finset.subset_univ C₂) (Finset.mem_univ 0) (by decide) zOther 2 9 D,
    advantage_corruptRefreshDealer_eq_one S C₁ C₂ (Finset.mem_univ 0) (Finset.mem_univ 1)
      (by decide) zOther hcov (by decide)⟩

end BoundaryChecks

end Cslib.Crypto.Protocols.Threshold.ThresholdECDSA
