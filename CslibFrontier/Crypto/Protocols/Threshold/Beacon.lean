/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.VRF
public import CslibFrontier.Crypto.Protocols.Threshold.BLS
public import CslibFrontier.Crypto.Protocols.Threshold.BLSSecurity
public import CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR
public import CslibFrontier.Languages.Probabilistic.Notation

import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Threshold Randomness Beacons (`drand`-Style Threshold BLS) and VRF Bridge

This module defines an **original** unified game-based interface for unbiasable distributed
randomness beacons (`ThresholdBeacon`), instantiates a `drand`-style threshold BLS beacon
(`blsBeacon`, `blsBeaconToVRF`, `pairingBLSBeacon`) directly on
`CslibFrontier.Crypto.Protocols.Threshold.BLS`, `Threshold.BLSSecurity`, and
`CslibFrontier.Crypto.Primitives.VRF`, proves asymptotic raw round-proof unforgeability under
`PrimeOrderGroupFamily.CoCDH` via an explicit uniform strict oracle-PPT reduction (not
`extractOutput` unpredictability or `H_out(σ)` output pseudorandomness; see `## Scope`), and
supplies checked last-revealer bias attack witnesses (`Game.succProbability = 1`,
`Game.advantage = 1`, and rushing-abort bias `3 / 4` vs `1 / 2`) alongside inline non-vacuity,
predictable-extractor boundary, and freshness-boundary witnesses.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.Beacon.KeySetup`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon`: documented key-setup and
  threshold-beacon interfaces.
* `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Authorized`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Complete`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Unique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.StronglyUnique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.honestBeaconGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.beaconBiasGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.beaconBiasAdvantage`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.beaconSteeringAdvantage`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.proofUnforgeabilityGame`: completeness,
  uniqueness, unbiasability/steering games, and typed adaptive raw-proof unforgeability game.
* `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconToVRF`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.pairingBLSBeacon`: `drand`-style threshold BLS beacon
  and `Cslib.Crypto.VRF` bridge over bilinear pairings.
* `Cslib.Crypto.Protocols.Threshold.Beacon.BeaconOracleOp`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.WordBeaconProofForger`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.wordBLSBeaconOracle`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconProofUnforgeabilityGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.BLSBeaconProofUnforgeable`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.beaconProofForgerToThreshBLSForger`: word-level
  threshold BLS raw round-proof unforgeability game and explicit uniform strict oracle-PPT
  reduction to `Threshold.BLS.wordThreshBLSEufCmaGame`.
* `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.lastRevealerGrindingAttacker`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.abortableXorBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.rushingAbortBeaconAttacker`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.nonUniqueBeacon`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.nonUniqueFlipAttacker`: concrete negative attack
  witnesses for last-revealer grinding (`succProbability = 1`, `steeringAdvantage = 1`),
  last-revealer rushing abort (`3 / 4` vs `1 / 2`, `biasAdvantage = 1 / 4`), and non-unique proof
  selection (`succProbability = 1`, `biasAdvantage = 1`).

## Main results

* `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Unique.beaconBiasAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.ThresholdBeacon.Unique.beaconSteeringAdvantage_eq_zero`:
  exact structural theorem showing every complete, unique threshold beacon has zero bias and zero
  steering advantage against every unbounded adversary and every target predicate.
* `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_complete`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_stronglyUnique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_unique`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_crossCoalition_combine_eq`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_biasAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconToVRF_completeOn`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconToVRF_stronglyUniqueOn`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_combine_eq_vrf_eval`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeacon_dlogProofForger_succProbability_eq_one`:
  completeness, unconditional uniqueness, zero bias, VRF bridge, and `= 1` broken-group DL attack
  for `blsBeacon`.
* `Cslib.Crypto.Protocols.Threshold.Beacon.isOraclePPT_beaconProofForgerToThreshBLSForger`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.blsBeaconProofUnforgeabilityGame_eq_threshBLSEufCmaGame`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.CoCDH.blsBeaconProofUnforgeable`: uniform strict
  oracle-PPT certificate, zero-loss game identity, and asymptotic threshold BLS raw round-proof
  unforgeability under `PrimeOrderGroupFamily.CoCDH` (reusing
  `Threshold.BLS.CoCDH.staticThreshBLSEUFCMA` with zero new hardness assumptions; does not prove
  `extractOutput` unpredictability or `H_out(σ)` output pseudorandomness).
* `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon_grinding_succProbability_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon_grinding_steeringAdvantage_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.xorBeacon_grinding_biasAdvantage_balanced`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.abortableXorBeacon_rushingAbort_prob_eq`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.abortableXorBeacon_rushingAbort_balanced`,
  `Cslib.Crypto.Protocols.Threshold.Beacon.nonUniqueBeacon_biasAdvantage_eq_one`: checked
  last-revealer grinding, rushing-abort (`3 / 4`), and non-unique proof bias attacks.

## Scope

This module provides an **original** unified threshold-beacon formalization and `Cslib.Crypto.VRF`
bridge. Only **raw round-proof (signature) unforgeability** is proved here
(`ThresholdBeacon.proofUnforgeabilityGame`, `BLSBeaconProofUnforgeable`,
`CoCDH.blsBeaconProofUnforgeable`): neither `extractOutput` unpredictability, bit/predicate
unpredictability, nor `drand`-style `H_out(σ)` output pseudorandomness is proved. In particular,
`proofUnforgeabilityGame` does not read `extractOutput`, and `blsBeaconProofUnforgeabilityGame`
models no output-extraction random oracle `H_out` (raw BLS proofs `σ` are publicly checkable via
the pairing and hence not pseudorandom, and choices such as `extract = fun _ => false` or
injective `extract σ = P.pair d σ (P.G₁.generator d)` yield outputs computable directly from
`(pk, hash r)` with zero queries despite proof unforgeability). Asymptotic proof unforgeability
(`CoCDH.blsBeaconProofUnforgeable`) inherits the scoped static-corruption, trusted-Feldman-dealing,
deterministic-schedule, per-round-freshness ROM model of
`CslibFrontier.Crypto.Protocols.Threshold.BLSSecurity` (`CoCDH.staticThreshBLSEUFCMA`, tracked in
`#5684`). All standalone probabilities are stated as `Pr[e] : ℝ` and all advantages in `ℝ≥0` via
`Game.advantage` / `Game.succProbability`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.5.1 (BLS signatures), Section 22.2 (threshold BLS), and Exercise 13.20 (VRFs);
  inherits the source-verification status of `Threshold.BLS`, `Threshold.BLSSecurity`, and
  `Primitives.VRF`.
* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*][Boldyreva2003] (historical provenance for
  non-interactive threshold BLS).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.Beacon

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Finset
open scoped NNReal

/-! ### 1. Canonical `ThresholdBeacon` and `ThresholdVRF` Interface -/

section Interface

/-- Key-generation output for a threshold randomness beacon: master public key `pk`, per-party
public verification keys `vk`, and per-party secret shares `sk`. -/
@[ext] structure KeySetup (Party PK VK SK : Type*) where
  /-- Master public key verifying final beacon outputs. -/
  pk : PK
  /-- Per-party public verification key verifying partial evaluations. -/
  vk : Party → VK
  /-- Per-party secret key share. -/
  sk : Party → SK

/-- Canonical `drand`-style threshold randomness beacon interface with privacy threshold
`threshold` (authorized coalitions satisfy `threshold + 1 ≤ |S|`). -/
structure ThresholdBeacon (Party PK VK SK Round Partial Proof Output : Type*) where
  /-- Privacy threshold `t`: at least `t + 1` parties are required to produce a round output. -/
  threshold : ℕ
  /-- Probabilistic setup generating `(pk, vk, sk)`. -/
  keyGen : PMF (KeySetup Party PK VK SK)
  /-- Deterministic partial beacon evaluation produced by one party for `round`. -/
  partialEval : SK → Round → Partial
  /-- Public verification of a party's partial evaluation against `(pk, vk_i, round)`. -/
  verifyPartial : PK → VK → Round → Partial → Prop
  /-- Deterministic aggregation of an authorized coalition's partial evaluations into a proof. -/
  combine : (S : Finset Party) → (S → Partial) → Proof
  /-- Public verification of a combined round proof against `(pk, round)`. -/
  verifyOutput : PK → Round → Proof → Prop
  /-- Deterministic randomness extraction from a valid round proof. -/
  extractOutput : Proof → Output

namespace ThresholdBeacon

variable {Party PK VK SK Round Partial Proof Output : Type*}

/-- A coalition `S` is authorized for `b` when `b.threshold + 1 ≤ S.card`. -/
@[expose] def Authorized (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) : Prop :=
  b.threshold + 1 ≤ S.card

/-- Linear characterization of `ThresholdBeacon.Authorized`. -/
@[scoped grind =]
theorem authorized_iff (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) :
    b.Authorized S ↔ b.threshold + 1 ≤ S.card := Iff.rfl

/-- Canonical honest round proof combined from coalition `S` under `setup`. -/
@[expose] def honestProof (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (setup : KeySetup Party PK VK SK) (S : Finset Party) (r : Round) : Proof :=
  b.combine S fun i => b.partialEval (setup.sk i.val) r

/-- **Completeness / liveness**: for every setup in `b.keyGen.support` and every round `r`, every
honest party's partial evaluation verifies and every authorized coalition `S` combines its honest
partial evaluations into a valid round proof. -/
@[expose] def Complete (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) : Prop :=
  ∀ setup ∈ b.keyGen.support, ∀ r : Round,
    (∀ i : Party, b.verifyPartial setup.pk (setup.vk i) r (b.partialEval (setup.sk i) r)) ∧
    ∀ (S : Finset Party), b.Authorized S → b.verifyOutput setup.pk r (b.honestProof setup S r)

/-- **Output uniqueness**: for every public key `pk` and round `r`, any two valid proofs extract
to the exact same beacon output. -/
@[expose] def Unique (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) : Prop :=
  ∀ pk r π₁ π₂, b.verifyOutput pk r π₁ → b.verifyOutput pk r π₂ →
    b.extractOutput π₁ = b.extractOutput π₂

/-- **Strong (proof) uniqueness**: for every public key `pk` and round `r`, at most one proof
verifies. -/
@[expose] def StronglyUnique
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) : Prop :=
  ∀ pk r π₁ π₂, b.verifyOutput pk r π₁ → b.verifyOutput pk r π₂ → π₁ = π₂

/-- Strong proof uniqueness implies output uniqueness. -/
theorem StronglyUnique.unique
    {b : ThresholdBeacon Party PK VK SK Round Partial Proof Output}
    (h : b.StronglyUnique) : b.Unique :=
  fun pk r π₁ π₂ h₁ h₂ => congrArg b.extractOutput (h pk r π₁ π₂ h₁ h₂)

/-- Honest beacon experiment for reference coalition `S`, round `r`, and target predicate `P`. -/
@[expose] noncomputable def honestBeaconGame
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) (r : Round) (P : Output → Bool) : Game :=
  b.keyGen.map fun setup => P (b.extractOutput (b.honestProof setup S r))

/-- **Beacon unbiasability game**: an unbounded rushing adversary `A` (even given the full
`KeySetup`) proposes a candidate proof `π` for round `r`; if `π` verifies under `setup.pk`, its
extracted output is accepted, otherwise honest liveness falls back to `honestProof setup S r`. -/
@[expose] noncomputable def beaconBiasGame
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) (r : Round) (P : Output → Bool)
    (A : KeySetup Party PK VK SK → PMF Proof) : Game :=
  open scoped Classical in
  b.keyGen.bind fun setup =>
    (A setup).map fun π =>
      P (if b.verifyOutput setup.pk r π then b.extractOutput π
        else b.extractOutput (b.honestProof setup S r))

/-- Bias advantage measuring how far adversary `A` shifts predicate `P` away from the honest
beacon distribution. -/
@[expose] noncomputable def beaconBiasAdvantage
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) (r : Round) (P : Output → Bool)
    (A : KeySetup Party PK VK SK → PMF Proof) : ℝ≥0 :=
  Game.advantage (b.beaconBiasGame S r P A) (b.honestBeaconGame S r P)

/-- Real-valued probability expansion of `beaconBiasAdvantage`. -/
theorem coe_beaconBiasAdvantage
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) (r : Round) (P : Output → Bool)
    (A : KeySetup Party PK VK SK → PMF Proof) :
    (b.beaconBiasAdvantage S r P A : ℝ) =
      |Pr[b.beaconBiasGame S r P A] - Pr[b.honestBeaconGame S r P]| := by
  rw [beaconBiasAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]

/-- Steering advantage measuring how far two adversarial strategies `A₁, A₀` can separate the
probability of predicate `P` on the verified round-`r` beacon output. -/
@[expose] noncomputable def beaconSteeringAdvantage
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output)
    (S : Finset Party) (r : Round) (P : Output → Bool)
    (A₁ A₀ : KeySetup Party PK VK SK → PMF Proof) : ℝ≥0 :=
  Game.advantage (b.beaconBiasGame S r P A₁) (b.beaconBiasGame S r P A₀)

/-- **Uniqueness implies exact zero bias**: for every complete, unique threshold beacon and any
authorized reference coalition `S`, every unbounded rushing adversary induces the exact honest
beacon distribution, achieving `beaconBiasAdvantage = 0`. -/
theorem Unique.beaconBiasAdvantage_eq_zero
    {b : ThresholdBeacon Party PK VK SK Round Partial Proof Output}
    (hcomp : b.Complete) (huniq : b.Unique) {S : Finset Party} (hS : b.Authorized S)
    (r : Round) (P : Output → Bool) (A : KeySetup Party PK VK SK → PMF Proof) :
    b.beaconBiasAdvantage S r P A = 0 ∧
      Pr[b.beaconBiasGame S r P A] = Pr[b.honestBeaconGame S r P] := by
  have heq : b.beaconBiasGame S r P A = b.honestBeaconGame S r P := by
    classical
    unfold beaconBiasGame honestBeaconGame
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun setup hsetup => ?_
    have hhon : b.verifyOutput setup.pk r (b.honestProof setup S r) := (hcomp setup hsetup r).2 S hS
    have hfun : (fun π => P (if b.verifyOutput setup.pk r π then b.extractOutput π
          else b.extractOutput (b.honestProof setup S r))) =
        fun _ => P (b.extractOutput (b.honestProof setup S r)) := by
      funext π
      split_ifs with hv
      · exact congrArg P (huniq setup.pk r π (b.honestProof setup S r) hv hhon)
      · rfl
    rw [hfun]
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  rw [beaconBiasAdvantage, heq, Game.advantage_self]
  exact ⟨rfl, rfl⟩

/-- **Uniqueness implies zero steering advantage**: no two adversarial strategies can separate the
beacon output distribution under a complete, unique threshold beacon. -/
theorem Unique.beaconSteeringAdvantage_eq_zero
    {b : ThresholdBeacon Party PK VK SK Round Partial Proof Output}
    (hcomp : b.Complete) (huniq : b.Unique) {S : Finset Party} (hS : b.Authorized S)
    (r : Round) (P : Output → Bool) (A₁ A₀ : KeySetup Party PK VK SK → PMF Proof) :
    b.beaconSteeringAdvantage S r P A₁ A₀ = 0 := by
  have h1 := (huniq.beaconBiasAdvantage_eq_zero hcomp hS r P A₁).1
  have h0 := (huniq.beaconBiasAdvantage_eq_zero hcomp hS r P A₀).1
  have hle : b.beaconSteeringAdvantage S r P A₁ A₀ ≤
      b.beaconBiasAdvantage S r P A₁ + b.beaconBiasAdvantage S r P A₀ := by
    unfold beaconSteeringAdvantage beaconBiasAdvantage
    game_trans (b.honestBeaconGame S r P) using [le_rfl, Game.advantage_comm _ _ |>.le]
  rw [h1, h0, add_zero] at hle
  exact le_antisymm hle zero_le

end ThresholdBeacon

/-! #### Typed adaptive raw-proof unforgeability game -/

section TypedProofUnforgeability

variable {Party PK VK SK Round Partial Proof Output : Type}

/-- Adaptive typed beacon proof forger for static corrupt coalition `I`: receives `(pk, vk, sk|_I)`,
makes adaptive partial-evaluation queries `(i, r)`, and outputs a target round and raw proof
`(r*, π*)` (this tests raw proof unforgeability, not `extractOutput` unpredictability). -/
abbrev TypedProofForger (Party PK VK SK Round Partial Proof : Type) (I : Finset Party) : Type :=
  PK → (Party → VK) → (I → SK) → ProbOracleComp (fun _ : Party × Round => Partial) (Round × Proof)

/-- Stateful partial-evaluation oracle logging every round `r` queried to an honest party
`i ∉ I`. -/
@[expose] def ThresholdBeacon.proofUnforgeabilityOracle [DecidableEq Party]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) (I : Finset Party)
    (setup : KeySetup Party PK VK SK) :
    (Party × Round) → StateT (List Round) ProbComp Partial
  | (i, r), log => pure (b.partialEval (setup.sk i) r, if i ∈ I then log else r :: log)

open scoped Classical in
/-- **Typed adaptive raw-proof unforgeability game** (does not read `b.extractOutput` and does not
measure `Output` unpredictability or pseudorandomness): samples `setup ← b.keyGen`, gives `A` the
public keys, corrupt shares `sk|_I`, and adaptive partial-evaluation oracle access, and accepts iff
`A` outputs a valid raw proof `(r*, π*)` for an unqueried round `r* ∉ queried`. -/
@[expose] noncomputable def ThresholdBeacon.proofUnforgeabilityGame
    [DecidableEq Party] [DecidableEq Round]
    (b : ThresholdBeacon Party PK VK SK Round Partial Proof Output) (I : Finset Party)
    (A : TypedProofForger Party PK VK SK Round Partial Proof I) : Game :=
  b.keyGen.bind fun setup =>
    (ProbComp.eval (((A setup.pk setup.vk fun i => setup.sk i.val).runState
      (b.proofUnforgeabilityOracle I setup)).run [])).map fun ⟨⟨rStar, πStar⟩, queried⟩ =>
        decide (b.verifyOutput setup.pk rStar πStar ∧ rStar ∉ queried)

end TypedProofUnforgeability

end Interface

/-! ### 2. `drand`-Style Threshold BLS Beacon and VRF Bridge -/

section BLSBeacon

variable {F Party G₀ G₁ Gₜ Round Output : Type*} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- **`drand`-style Threshold BLS Beacon** instantiated directly on `Threshold.BLS` and
`Shamir.Feldman`: master key `pk = α • g₁`, verification key shares `vk_i = share_i • g₁`,
partial beacon evaluation `share_i • hash r`, Lagrange aggregation `BLS.aggregateSig`, and
pairing verification `BLS.verifySig`. -/
@[expose] noncomputable def blsBeacon (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    ThresholdBeacon Party G₁ G₁ F Round G₀ G₀ Output where
  threshold := params.threshold
  keyGen := (PMF.uniformOfFintype (F × Shamir.Randomness params)).map fun ⟨α, r⟩ =>
    { pk := α • g₁
      vk := fun i => Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g₁ r α)
        (params.point i)
      sk := Shamir.share params r α }
  partialEval sk_i r := sk_i • hash r
  verifyPartial _ vk_i r σ_i := BLS.verifySig pair g₁ vk_i (hash r) σ_i
  combine S σ := BLS.aggregateSig params S σ
  verifyOutput pk r σ := BLS.verifySig pair g₁ pk (hash r) σ
  extractOutput := extract

/-- The threshold of `blsBeacon` is `params.threshold`. -/
@[simp, scoped grind =]
theorem blsBeacon_threshold (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).threshold = params.threshold := rfl

/-- Output verification of `blsBeacon` is `BLS.verifySig`. -/
@[simp, scoped grind =]
theorem blsBeacon_verifyOutput (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    (pk : G₁) (r : Round) (σ : G₀) :
    (blsBeacon pair g₁ params hash extract).verifyOutput pk r σ =
      BLS.verifySig pair g₁ pk (hash r) σ := rfl

/-- Output extraction of `blsBeacon` is `extract`. -/
@[simp, scoped grind =]
theorem blsBeacon_extractOutput (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) (σ : G₀) :
    (blsBeacon pair g₁ params hash extract).extractOutput σ = extract σ := rfl

/-- **Completeness / liveness of `blsBeacon`**: every honest partial evaluation verifies and
every authorized coalition aggregates to a valid round signature. -/
theorem blsBeacon_complete (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).Complete := by
  intro setup hsetup r
  rw [blsBeacon, PMF.mem_support_map_iff] at hsetup
  rcases hsetup with ⟨⟨α, tail⟩, -, rfl⟩
  refine ⟨fun i => BLS.verifySig_honest pair g₁ params tail α i (hash r), fun S hS => ?_⟩
  have hagg : (blsBeacon pair g₁ params hash extract).honestProof
      ⟨α • g₁, fun i => Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g₁ tail α)
        (params.point i), Shamir.share params tail α⟩ S r = α • hash r :=
    BLS.aggregateSig_honest params tail α hS (hash r)
  rw [blsBeacon_verifyOutput, hagg, BLS.verifySig]
  dsimp only
  rw [map_smul, LinearMap.smul_apply, map_smul]

/-- **Unconditional strong proof uniqueness of `blsBeacon`**: whenever `σ ↦ pair σ g₁` is
injective, at most one proof verifies for any public key `pk` and round `r`. -/
theorem blsBeacon_stronglyUnique {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).StronglyUnique :=
  fun _ _ _ _ h₁ h₂ => hpair (h₁.trans h₂.symm)

/-- **Unconditional output uniqueness of `blsBeacon`** when `σ ↦ pair σ g₁` is injective. -/
theorem blsBeacon_unique {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeacon pair g₁ params hash extract).Unique :=
  (blsBeacon_stronglyUnique hpair params hash extract).unique

/-- **Cross-coalition aggregation agreement**: for *any* Feldman commitment vector `C` and any two
authorized coalitions with verified partial evaluations, `blsBeacon.combine` produces the exact
same round proof (reusing `BLS.aggregateSig_eq_of_verifySig_two`). -/
theorem blsBeacon_crossCoalition_combine_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    (C : Fin (params.threshold + 1) → G₁) {S₁ S₂ : Finset Party}
    (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (r : Round) (σ₁ : S₁ → G₀) (σ₂ : S₂ → G₀)
    (hver₁ : ∀ i : S₁, (blsBeacon pair g₁ params hash extract).verifyPartial (C 0)
      (Shamir.Feldman.evalCommit C (params.point i.val)) r (σ₁ i))
    (hver₂ : ∀ i : S₂, (blsBeacon pair g₁ params hash extract).verifyPartial (C 0)
      (Shamir.Feldman.evalCommit C (params.point i.val)) r (σ₂ i)) :
    (blsBeacon pair g₁ params hash extract).combine S₁ σ₁ =
      (blsBeacon pair g₁ params hash extract).combine S₂ σ₂ :=
  BLS.aggregateSig_eq_of_verifySig_two hpair params C hS₁ hS₂ (hash r) σ₁ σ₂ hver₁ hver₂

/-- **Unconditional zero bias of `blsBeacon`** (also a `< 1` non-vacuity witness): when
`σ ↦ pair σ g₁` is injective and `S` is authorized, every unbounded rushing adversary has exact
bias advantage `0` and steering advantage `0`. -/
theorem blsBeacon_biasAdvantage_eq_zero {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    {S : Finset Party} (hS : Shamir.authorized params S) (r : Round) (P : Output → Bool)
    (A : KeySetup Party G₁ G₁ F → PMF G₀) :
    (blsBeacon pair g₁ params hash extract).beaconBiasAdvantage S r P A = 0 ∧
      Pr[(blsBeacon pair g₁ params hash extract).beaconBiasGame S r P A] =
        Pr[(blsBeacon pair g₁ params hash extract).honestBeaconGame S r P] :=
  (blsBeacon_unique hpair params hash extract).beaconBiasAdvantage_eq_zero
    (blsBeacon_complete pair g₁ params hash extract) hS r P A

/-- **Zero steering advantage for `blsBeacon`**. -/
theorem blsBeacon_steeringAdvantage_eq_zero {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (hash : Round → G₀) (extract : G₀ → Output)
    {S : Finset Party} (hS : Shamir.authorized params S) (r : Round) (P : Output → Bool)
    (A₁ A₀ : KeySetup Party G₁ G₁ F → PMF G₀) :
    (blsBeacon pair g₁ params hash extract).beaconSteeringAdvantage S r P A₁ A₀ = 0 :=
  (blsBeacon_unique hpair params hash extract).beaconSteeringAdvantage_eq_zero
    (blsBeacon_complete pair g₁ params hash extract) hS r P A₁ A₀

end BLSBeacon

section BLSVRFBridge

section SingleKeyVRF

variable {F G₀ G₁ Gₜ Round Output : Type} [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Canonical single-key `Cslib.Crypto.VRF` underlying `blsBeacon`. -/
@[expose] noncomputable def blsBeaconToVRF [DecidableEq Gₜ] [DecidableEq Output]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    Cslib.Crypto.VRF G₁ F Round Output G₀ where
  keyGen := do
    let α ← $ᵗ F
    pure (α • g₁, α)
  eval α r := (extract (α • hash r), α • hash r)
  verify pk r y π := decide (pair π g₁ = pair (hash r) pk ∧ extract π = y)

/-- **VRF completeness of `blsBeaconToVRF`**: every key pair in `keyGen.support` and every round
`r` verifies under `blsBeaconToVRF`. -/
theorem blsBeaconToVRF_completeOn [DecidableEq Gₜ] [DecidableEq Output]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeaconToVRF pair g₁ hash extract).CompleteOn (fun _ _ => True) := by
  intro pk α hsupp r _
  simp only [blsBeaconToVRF] at hsupp
  supp_cases hsupp
  simp [blsBeaconToVRF, map_smul]

/-- **Unconditional VRF strong uniqueness of `blsBeaconToVRF`**: when `σ ↦ pair σ g₁` is
injective, both the output `y` and proof `π` are uniquely determined for every public key `pk`
and round `r`. -/
theorem blsBeaconToVRF_stronglyUniqueOn [DecidableEq Gₜ] [DecidableEq Output]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeaconToVRF pair g₁ hash extract).StronglyUniqueOn (fun _ => True) := by
  intro pk _ r y₁ y₂ π₁ π₂ h₁ h₂
  simp only [blsBeaconToVRF, decide_eq_true_eq] at h₁ h₂
  have hπ : π₁ = π₂ := hpair (h₁.1.trans h₂.1.symm)
  exact ⟨h₁.2.symm.trans ((congrArg extract hπ).trans h₂.2), hπ⟩

/-- **VRF output uniqueness of `blsBeaconToVRF`** via `StronglyUniqueOn.uniqueOn`. -/
theorem blsBeaconToVRF_uniqueOn [DecidableEq Gₜ] [DecidableEq Output]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hash : Round → G₀) (extract : G₀ → Output) :
    (blsBeaconToVRF pair g₁ hash extract).UniqueOn (fun _ => True) :=
  (blsBeaconToVRF_stronglyUniqueOn hpair hash extract).uniqueOn

end SingleKeyVRF

variable {F Party G₀ G₁ Gₜ Round Output : Type} [Field F] [Fintype F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- **Threshold-to-VRF agreement**: combining honest partial evaluations of `blsBeacon` over any
authorized coalition `S` produces the exact same `(output, proof)` as `blsBeaconToVRF.eval α r`. -/
theorem blsBeacon_combine_eq_vrf_eval [DecidableEq Gₜ] [DecidableEq Output]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output)
    (α : F) (tail : Shamir.Randomness params) {S : Finset Party} (hS : Shamir.authorized params S)
    (r : Round) :
    let π := (blsBeacon pair g₁ params hash extract).combine S
      (fun i => (blsBeacon pair g₁ params hash extract).partialEval
        (Shamir.share params tail α i) r)
    ((blsBeacon pair g₁ params hash extract).extractOutput π, π) =
      (blsBeaconToVRF pair g₁ hash extract).eval α r := by
  have hπ : BLS.aggregateSig params S (fun i : S => Shamir.share params tail α i • hash r) =
      α • hash r := BLS.aggregateSig_honest params tail α hS (hash r)
  simp [blsBeacon, blsBeaconToVRF, hπ]

/-! Non-vacuity (`< 1`) witness in `ThresholdBeacon.proofUnforgeabilityGame`: when
`pair (hash rStar) g₁ ≠ 0`, a blind forger outputting `(rStar, 0)` succeeds with exact
probability `1 / |F| < 1`. -/
private example [DecidableEq Party] [DecidableEq Round]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output) (I : Finset Party) (rStar : Round)
    (hnondeg : pair (hash rStar) g₁ ≠ 0) :
    let A : TypedProofForger Party G₁ G₁ F Round G₀ G₀ I := fun _ _ _ => pure (rStar, 0)
    Game.succProbability ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) =
        (Fintype.card F : ℝ≥0)⁻¹ ∧
      Game.succProbability ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) <
        1 := by
  classical
  intro A
  have hgame : (blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A =
      (PMF.uniformOfFintype F).bind fun α => PMF.pure (decide (0 = α)) := by
    unfold ThresholdBeacon.proofUnforgeabilityGame blsBeacon
    dsimp only [A]
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.bind_map, PMF.pure_map]
    change PMF.map (fun p : F × Shamir.Randomness params =>
        decide (BLS.verifySig pair g₁ (p.1 • g₁) (hash rStar) 0 ∧ rStar ∉ ([] : List Round)))
      (PMF.uniformOfFintype (F × Shamir.Randomness params)) = _
    rw [← Probability.PMF.uniformOfFintype_bind_map
      (f := fun (α : F) (_ : Shamir.Randomness params) =>
        decide (BLS.verifySig pair g₁ (α • g₁) (hash rStar) 0 ∧ rStar ∉ ([] : List Round)))]
    congr 1
    funext α
    have hiff : BLS.verifySig pair g₁ (α • g₁) (hash rStar) 0 ↔ 0 = α := by
      rw [BLS.verifySig, map_zero, LinearMap.zero_apply, map_smul, eq_comm, smul_eq_zero]
      simp [hnondeg, eq_comm]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, hiff, PMF.map, Function.comp_def,
      PMF.bind_const]
  have hnn : Game.succProbability
      ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) =
      (Fintype.card F : ℝ≥0)⁻¹ := by
    rw [hgame, Game.succProbability, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true]
    simp
  have hcard : (1 : ℝ≥0) < (Fintype.card F : ℝ≥0) := by
    exact_mod_cast Fintype.one_lt_card
  refine ⟨hnn, ?_⟩
  rw [hnn]
  exact inv_lt_one_of_one_lt₀ hcard

/-- Broken-group discrete-log proof forger for `ThresholdBeacon.proofUnforgeabilityGame`: recovers
`α = inv pk` from the public key and outputs `(rStar, inv pk • hash rStar)` without queries. -/
@[expose] def blsDLogProofForger {Party G₁ F Round G₀ : Type} [SMul F G₀]
    (inv : G₁ → F) (hash : Round → G₀) (I : Finset Party) (rStar : Round) :
    TypedProofForger Party G₁ G₁ F Round G₀ G₀ I :=
  fun pk _ _ => pure (rStar, inv pk • hash rStar)

/-- **Checked attack witness (`= 1`) on `ThresholdBeacon.proofUnforgeabilityGame`**: when `inv`
inverts `α ↦ α • g₁`, `blsDLogProofForger` forges round `rStar`'s raw proof with
`Game.succProbability = 1` and `Pr[...] = 1`. -/
theorem blsBeacon_dlogProofForger_succProbability_eq_one [DecidableEq Party] [DecidableEq Round]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output) (inv : G₁ → F) (hinv : ∀ α : F, inv (α • g₁) = α)
    (I : Finset Party) (rStar : Round) :
    Game.succProbability
        ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I
          (blsDLogProofForger inv hash I rStar)) = 1 ∧
      Pr[(blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I
          (blsDLogProofForger inv hash I rStar)] = 1 := by
  have hgame : (blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I
        (blsDLogProofForger inv hash I rStar) = PMF.pure true := by
    classical
    unfold ThresholdBeacon.proofUnforgeabilityGame blsBeacon blsDLogProofForger
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.bind_map, PMF.pure_map, Function.comp_def, hinv, BLS.verifySig, map_smul,
      LinearMap.smul_apply, List.not_mem_nil, not_false_eq_true, and_self, decide_true]
    exact PMF.bind_const _ _
  rw [hgame]
  exact ⟨by simp [Game.succProbability], by simp⟩

/-! Freshness-boundary witness (`= 0`) on `ThresholdBeacon.proofUnforgeabilityGame`: even with a
valid proof `inv pk • hash rStar`, querying an honest party `iHonest ∉ I` on `rStar` logs `rStar`
and forces `proofUnforgeabilityGame` to reject with exact `Game.succProbability = 0`. -/
private example [DecidableEq Party] [DecidableEq Round]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (hash : Round → G₀) (extract : G₀ → Output) (inv : G₁ → F) {I : Finset Party}
    {iHonest : Party} (hHonest : iHonest ∉ I) (rStar : Round) :
    let A : TypedProofForger Party G₁ G₁ F Round G₀ G₀ I := fun pk _ _ => do
      let _ ← ProbOracleComp.query (iHonest, rStar)
      return (rStar, inv pk • hash rStar)
    Game.succProbability ((blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A) =
      0 := by
  intro A
  have hgame : (blsBeacon pair g₁ params hash extract).proofUnforgeabilityGame I A =
      PMF.pure false := by
    classical
    unfold ThresholdBeacon.proofUnforgeabilityGame blsBeacon
    dsimp only [A]
    simp only [ProbOracleComp.runState, runWith_norm, pmf_norm,
      ThresholdBeacon.proofUnforgeabilityOracle, hHonest, ↓reduceIte, List.mem_cons, true_or,
      not_true_eq_false, and_false, decide_false]
    exact PMF.bind_const _ _
  rw [hgame]
  simp [Game.succProbability]

/-- Specialization of `blsBeacon` to a `PairingGroupFamily` at parameters `d`, automatically
inheriting `P.pair_right_generator_injective d` for unconditional uniqueness and zero bias. -/
@[expose] noncomputable def pairingBLSBeacon (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Party Round Output : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party)
    (hash : Round → P.G₀.Carrier d) (extract : P.G₀.Carrier d → Output) :
    ThresholdBeacon Party (P.G₁.Carrier d) (P.G₁.Carrier d) (ZMod (P.G₀.order d))
      Round (P.G₀.Carrier d) (P.G₀.Carrier d) Output :=
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  blsBeacon (P.pair d) (P.G₁.generator d) params hash extract

/-- Every `pairingBLSBeacon` is complete, strongly unique, and has zero bias advantage for every
authorized reference coalition `S`, round `r`, predicate `P`, and adversary `A`. -/
theorem pairingBLSBeacon_complete_unique_unbiasable (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Party Round Output : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party)
    (hash : Round → P.G₀.Carrier d) (extract : P.G₀.Carrier d → Output) :
    (pairingBLSBeacon P d params hash extract).Complete ∧
      (pairingBLSBeacon P d params hash extract).StronglyUnique ∧
      ∀ (S : Finset Party), Shamir.authorized params S → ∀ r pred A,
        (pairingBLSBeacon P d params hash extract).beaconBiasAdvantage S r pred A = 0 := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  exact ⟨blsBeacon_complete (P.pair d) (P.G₁.generator d) params hash extract,
    blsBeacon_stronglyUnique (P.pair_right_generator_injective d) params hash extract,
    fun S hS r pred A =>
      (blsBeacon_biasAdvantage_eq_zero (P.pair_right_generator_injective d) params hash extract hS r
        pred A).1⟩

/-! Negative boundary witness showing why `proofUnforgeabilityGame` does NOT capture `extractOutput`
unpredictability: both the constant-output beacon (`extract := fun _ => false`) and the injective
pairing-output beacon (`extract := fun σ => P.pair d σ (P.G₁.generator d)`) have the exact same
`proofUnforgeabilityGame` as `extract := id` (`rfl`) while their extracted honest outputs are
deterministically computable from public `(setup.pk, hash r)` in zero queries. -/
private example (P : PairingGroupFamily) (d : P.G₀.Desc) {Party Round : Type} [Fintype Party]
    [DecidableEq Party] [DecidableEq Round]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (hash : Round → P.G₀.Carrier d)
    (I : Finset Party)
    (A : TypedProofForger Party (P.G₁.Carrier d) (P.G₁.Carrier d) (ZMod (P.G₀.order d)) Round
      (P.G₀.Carrier d) (P.G₀.Carrier d) I) :
    let bConst := pairingBLSBeacon P d params hash (fun _ => false)
    let bPair := pairingBLSBeacon P d params hash (fun σ => P.pair d σ (P.G₁.generator d))
    let bId := pairingBLSBeacon P d params hash id
    bConst.proofUnforgeabilityGame I A = bId.proofUnforgeabilityGame I A ∧
    bPair.proofUnforgeabilityGame I A = bId.proofUnforgeabilityGame I A ∧
    Function.Injective bPair.extractOutput ∧
    (∀ setup ∈ bPair.keyGen.support, ∀ S, Shamir.authorized params S → ∀ r,
      bConst.extractOutput (bConst.honestProof setup S r) = false ∧
      bPair.extractOutput (bPair.honestProof setup S r) = P.pair d (hash r) setup.pk) := by
  intro bConst bPair bId
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine ⟨rfl, rfl, P.pair_right_generator_injective d, fun setup hsetup S hS r => ⟨rfl, ?_⟩⟩
  have hcomp := (pairingBLSBeacon_complete_unique_unbiasable P d params hash
    (fun σ => P.pair d σ (P.G₁.generator d))).1 setup hsetup r
  exact hcomp.2 S hS

end BLSVRFBridge

/-! ### 3. Asymptotic Raw Round-Proof Unforgeability of Threshold BLS Beacon under `CoCDH` -/

section AsymptoticBLSBeacon

open _root_.Turing.MultiTapeTM
open Cslib.Crypto.Protocols
open scoped Cslib.Crypto.Protocols.Threshold.BLS

/-- Oracle channels of the word-level threshold BLS beacon raw-proof unforgeability game (no
output-extraction random oracle `H_out` is modeled here). -/
inductive BeaconOracleOp where
  /-- Partial beacon evaluation taking `encProd encNat encNat (i, round)`. -/
  | partialEval
  /-- Random oracle `H : List Bool → G₀`. -/
  | hash
  deriving DecidableEq

/-- Constructive finite enumeration of `BeaconOracleOp`. -/
instance instFinEnumBeaconOracleOp : FinEnum BeaconOracleOp :=
  FinEnum.ofList [.partialEval, .hash] fun op => by cases op <;> simp

/-- A word-level static-corruption threshold BLS beacon proof forger receiving
`(n, d, commitments, corruptShares)` with adaptive oracle access to `partialEval` and `hash`,
outputting a target round number and candidate raw BLS proof `(round*, proof*)`. -/
abbrev WordBeaconProofForger (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc → List (List Bool) → List ℕ → FunctionOracleComp BeaconOracleOp (ℕ × List Bool)

/-- Uniform strict oracle-PPT admissibility for a `WordBeaconProofForger`. -/
@[expose] def WordBeaconProofForger.IsOraclePPT {P : PairingGroupFamily}
    (A : WordBeaconProofForger P) : Prop :=
  IsOraclePPTOn (BLS.encThreshBLSPublicInput P) (encProd encNat encBits)
    (fun x => A x.secParam x.groupParameters x.commitments x.corruptShares)

/-- Stateful oracle for the word-level threshold BLS beacon raw-proof unforgeability game: hash
queries consult `ROMSignature.oracle (P.G₀.Carrier d)`; partial-evaluation queries decode
`(i, round)` via `(Decoder.nat.pair Decoder.nat).decode`, return `[]` without querying or logging
when `N ≤ i`, and otherwise return `P.G₀.encode d (share_i • H(encNat round))`, logging `round` iff
`i ∉ corrupt`. -/
@[expose] noncomputable def wordBLSBeaconOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq)) :
    BeaconOracleOp × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List ℕ) PMF (List Bool)
  | (.hash, m), (cache, queried) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', queried))
  | (.partialEval, payload), (cache, queried) =>
      let decoded := (Decoder.nat.pair Decoder.nat).decode payload
      if hi : decoded.1 < N then do
        let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) (encNat decoded.2) cache
        let s :=
          letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
          Shamir.share (Shamir.zmodShamirParams ht hNq) r α ⟨decoded.1, hi⟩
        let queried' := if corrupt.contains decoded.1 then queried else decoded.2 :: queried
        return (P.G₀.encode d (s • h), (cache', queried'))
      else
        PMF.pure ([], (cache, queried))

/-- **Word-level static-corruption threshold BLS beacon raw-proof unforgeability game** (trusted
Feldman dealing, deterministic schedule `cfg`, per-round freshness; verifies only the raw BLS
proof/signature without modeling `extractOutput` or an output-extraction random oracle `H_out`):
samples the master secret `α` and `t` Shamir tail coefficients via `sampleExp`, runs `A` with
adaptive `partialEval` and `hash` oracles, and accepts iff `(round*, proof*)` verifies under
`P.blsNativeROMScheme n d` on message `encNat round*` and `round*` was never queried to an honest
party (`i ∉ cfg.corrupt n`). -/
@[expose] noncomputable def blsBeaconProofUnforgeabilityGame (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordBeaconProofForger P.toPairingGroupFamily) (n : ℕ) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  (ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun αNat =>
    (ProbComp.eval (OracleComp.replicate (cfg.threshold n) (P.G₀.sampleExp n d))).bind fun rNats =>
      let α : ZMod (P.G₀.order d) := αNat
      let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
      let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
      let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
      let corruptShares := (cfg.corrupt n).map fun i =>
        if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
      (ProbOracleComp.runWith
          (wordBLSBeaconOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
            (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
          (A n d commitWords corruptShares) ([], [])).bind
        fun ⟨⟨roundStar, proofStar⟩, ⟨cache, queried⟩⟩ =>
        ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          ((P.blsNativeROMScheme n d).verify (P.G₁.encode d (α • P.G₁.generator d))
            (encNat roundStar) proofStar)).run cache).map fun ⟨verified, _⟩ =>
              verified && !queried.contains roundStar

/-- **Asymptotic threshold BLS beacon raw-proof unforgeability** (raw BLS proof/signature
unforgeability only; does not establish `extractOutput` unpredictability or `H_out(σ)` output
pseudorandomness): every uniform strict oracle-PPT `WordBeaconProofForger` wins
`blsBeaconProofUnforgeabilityGame P cfg A n` with negligible probability. -/
@[expose] def BLSBeaconProofUnforgeable (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))] : Prop :=
  ∀ A : WordBeaconProofForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (blsBeaconProofUnforgeabilityGame P cfg A n)

/-- Stateless oracle adapter translating `BeaconOracleOp` queries into `BLS.ThreshBLSOracleOp`
queries by encoding round numbers via `encNat` and bounding replies to `P.G₀.elemLenBound d`. -/
private noncomputable def beaconToThreshBLSHandler (P : PairingGroupFamily) (d : P.G₀.Desc) :
    BeaconOracleOp × List Bool → FunctionOracleComp BLS.ThreshBLSOracleOp (List Bool)
  | (.hash, m) =>
      List.take (P.G₀.elemLenBound d) <$> ProbOracleComp.query (BLS.ThreshBLSOracleOp.hash, m)
  | (.partialEval, payload) =>
      let decoded := (Decoder.nat.pair Decoder.nat).decode payload
      List.take (P.G₀.elemLenBound d) <$> ProbOracleComp.query
        (BLS.ThreshBLSOracleOp.partialSign, encProd encNat encBits (decoded.1, encNat decoded.2))

/-- **Explicit uniform strict oracle-PPT reduction** from a threshold BLS beacon proof forger to a
static-corruption threshold BLS EUF-CMA forger (`BLS.WordThreshBLSForger`): translates each
`partialEval (i, round)` query into `partialSign (i, encNat round)` and forwards `(round*, proof*)`
as `(encNat round*, proof*)`. -/
noncomputable def beaconProofForgerToThreshBLSForger {P : PairingGroupFamily}
    (A : WordBeaconProofForger P) : BLS.WordThreshBLSForger P :=
  fun n d commits corruptShares =>
    (fun p => (encNat p.1, p.2)) <$>
      ProbOracleComp.simulate (beaconToThreshBLSHandler P d) (A n d commits corruptShares)

private theorem isOraclePPTOn_beaconToThreshBLSHandler (P : PairingGroupFamily) :
    IsOraclePPTOn
      (encStatelessHandlerCall (BLS.encThreshBLSPublicInput P) (encFinEnum BeaconOracleOp)) encBits
      (fun ⟨caller, req⟩ => beaconToThreshBLSHandler P caller.groupParameters req) := by
  have _ := (Decoder.nat.pair Decoder.nat).computableInPolyTime
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum BeaconOracleOp)
    (tag := fun ⟨_, op, _⟩ => op)
    (branch := fun op ⟨caller, _, word⟩ =>
      beaconToThreshBLSHandler P caller.groupParameters (op, word))
    (by realize_ppt [encStatelessHandlerCall]) fun op => ?_).congr
    fun _ _ _ _ => rfl
  cases op with
  | hash => realize_ppt [beaconToThreshBLSHandler, encStatelessHandlerCall]
  | partialEval => realize_ppt [beaconToThreshBLSHandler, encStatelessHandlerCall]

/-- **Uniform strict oracle-PPT certificate**: `beaconProofForgerToThreshBLSForger A` is
`BLS.WordThreshBLSForger.IsOraclePPT` whenever `A` is `WordBeaconProofForger.IsOraclePPT`. -/
theorem isOraclePPT_beaconProofForgerToThreshBLSForger {P : PairingGroupFamily}
    {A : WordBeaconProofForger P} (hA : A.IsOraclePPT) :
    (beaconProofForgerToThreshBLSForger A).IsOraclePPT := by
  have hsim : IsOraclePPTOn (BLS.encThreshBLSPublicInput P) (encProd encNat encBits)
      (fun x => ProbOracleComp.simulate (beaconToThreshBLSHandler P x.groupParameters)
        (A x.secParam x.groupParameters x.commitments x.corruptShares)) :=
    hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum BeaconOracleOp)
      (prepare := id) (ComputableInPolyTime.id') (isOraclePPTOn_beaconToThreshBLSHandler P)
  have hmap : ComputableInPolyTime (fun p : ℕ × List Bool => (encNat p.1, p.2))
      (encProd encNat encBits) (encProd encBits encBits) := by
    polytime
  exact hsim.map hmap

private theorem beaconToThreshBLS_step_sim (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (Shamir.zmodShamirParams ht hNq))
    (q : BeaconOracleOp × List Bool)
    (st : List (List Bool × P.G₀.Carrier d) × List ℕ) :
    (wordBLSBeaconOracle P d ht hNq corrupt α r q st).map
        (fun ⟨a, cache, queried⟩ => (a, (cache, queried.map encNat))) =
      ProbOracleComp.runWith (BLS.wordThreshBLSOracle P d ht hNq corrupt α r)
        (beaconToThreshBLSHandler P d q) (st.1, st.2.map encNat) := by
  rcases q with ⟨op, word⟩
  cases op with
  | hash =>
    simp only [wordBLSBeaconOracle, beaconToThreshBLSHandler, BLS.wordThreshBLSOracle,
      runWith_norm, pmf_norm]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => by
      simp [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d h)]
  | partialEval =>
    simp only [wordBLSBeaconOracle, beaconToThreshBLSHandler, BLS.wordThreshBLSOracle,
      runWith_norm, (Decoder.nat.pair Decoder.bits).decode_enc]
    by_cases hi : ((Decoder.nat.pair Decoder.nat).decode word).1 < N
    · simp only [hi, ↓reduceDIte, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => ?_
      split_ifs <;>
        simp [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d _)]
    · simp [hi, pmf_norm]

/-- **Exact zero-loss game identity**: `blsBeaconProofUnforgeabilityGame` has the exact same
distribution as `BLS.wordThreshBLSEufCmaGame` run on `beaconProofForgerToThreshBLSForger A`. -/
theorem blsBeaconProofUnforgeabilityGame_eq_threshBLSEufCmaGame (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordBeaconProofForger P.toPairingGroupFamily) (n : ℕ) :
    blsBeaconProofUnforgeabilityGame P cfg A n =
      BLS.wordThreshBLSEufCmaGame P cfg (beaconProofForgerToThreshBLSForger A) n := by
  unfold blsBeaconProofUnforgeabilityGame BLS.wordThreshBLSEufCmaGame
    beaconProofForgerToThreshBLSForger
  refine Probability.PMF.bind_congr_on_support _ _ _ fun αNat _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun rNats _ => ?_
  dsimp only
  let d := cfg.description n
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := Shamir.zmodShamirParams (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let α : ZMod (P.G₀.order d) := αNat
  let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
  let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
  let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
  let corruptShares := (cfg.corrupt n).map fun i =>
    if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, PMF.bind_map]
  have hsim := (ProbOracleComp.runWith_map_state
    (wordBLSBeaconOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
      (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
    (fun q s => ProbOracleComp.runWith
      (BLS.wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
      (beaconToThreshBLSHandler P.toPairingGroupFamily d q) s)
    (represent := fun s : List (List Bool × P.G₀.Carrier d) × List ℕ => (s.1, s.2.map encNat))
    (fun q s => beaconToThreshBLS_step_sim P.toPairingGroupFamily d
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n) (cfg.corrupt n) α r q s)
    (A n d commitWords corruptShares) ([], [])).symm
  simp only [List.map_nil] at hsim
  rw [hsim, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _
    fun ⟨⟨roundStar, proofStar⟩, ⟨cache, queried⟩⟩ _ => ?_
  simp only [Function.comp_def, Prod.map_apply, id_eq]
  congr 1
  funext ⟨verified, _⟩
  have hmem : (queried.map encNat).contains (encNat roundStar) = queried.contains roundStar := by
    simp [List.contains_eq_mem]
  rw [hmem]

/-- **Asymptotic raw round-proof unforgeability of the threshold BLS beacon under `CoCDH`** (proves
only raw BLS proof/signature unforgeability, NOT `extractOutput` unpredictability or `drand`-style
`H_out(σ)` output pseudorandomness): under `PrimeOrderGroupFamily.CoCDH` (zero new hardness
assumptions), every uniform strict oracle-PPT `WordBeaconProofForger` succeeds in
`blsBeaconProofUnforgeabilityGame` with negligible probability. -/
theorem CoCDH.blsBeaconProofUnforgeable (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (cfg.description n)) :
    BLSBeaconProofUnforgeable P cfg := by
  intro A hA
  have hneg := BLS.CoCDH.staticThreshBLSEUFCMA P cfg hCoCDH
    (beaconProofForgerToThreshBLSForger A) (isOraclePPT_beaconProofForgerToThreshBLSForger hA)
  exact hneg.congr fun n => by
    rw [blsBeaconProofUnforgeabilityGame_eq_threshBLSEufCmaGame P cfg A n]

/-! Freshness-boundary oracle-PPT witness (`= 0`) on `blsBeaconProofUnforgeabilityGame`: when
`honestParty < cfg.numParties n` and `honestParty ∉ cfg.corrupt n`, querying `.partialEval` on
`(honestParty, roundStar)` is uniformly strict oracle-PPT, logs `roundStar`, and forces
`blsBeaconProofUnforgeabilityGame` to reject with exact `Game.succProbability = 0`. -/
private example (P : DecodablePairingGroupFamily)
    (cfg : BLS.ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (honestParty roundStar n : ℕ)
    (hlt : honestParty < cfg.numParties n) (hnot : honestParty ∉ cfg.corrupt n) :
    let A : WordBeaconProofForger P.toPairingGroupFamily := fun _ _ _ _ => do
      let _ ← List.take 0 <$>
        ProbOracleComp.query
          (BeaconOracleOp.partialEval, encProd encNat encNat (honestParty, roundStar))
      return (roundStar, [])
    A.IsOraclePPT ∧
      Game.succProbability (blsBeaconProofUnforgeabilityGame P cfg A n) = 0 := by
  intro A
  have hA : A.IsOraclePPT := by
    unfold WordBeaconProofForger.IsOraclePPT
    dsimp only [A]
    realize_ppt
  have hcontains : (cfg.corrupt n).contains honestParty = false := by
    simp [List.contains_eq_mem, hnot]
  have hdec : (Decoder.nat.pair Decoder.nat).decode
      (encProd encNat encNat (honestParty, roundStar)) = (honestParty, roundStar) :=
    (Decoder.nat.pair Decoder.nat).decode_enc (honestParty, roundStar)
  have hgame : blsBeaconProofUnforgeabilityGame P cfg A n = PMF.pure false := by
    unfold blsBeaconProofUnforgeabilityGame
    dsimp only [A]
    simp only [runWith_norm, wordBLSBeaconOracle, hdec, hlt, ↓reduceDIte, hcontains,
      Bool.false_eq_true, ↓reduceIte, pmf_norm, List.contains_cons, beq_self_eq_true,
      Bool.true_or, Bool.not_true, Bool.and_false]
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  refine ⟨hA, ?_⟩
  rw [hgame]
  simp [Game.succProbability]

end AsymptoticBLSBeacon

/-! ### 4. Checked Last-Revealer Bias Attack Witnesses (`adv = 1` and Rushing Abort `3 / 4`) -/

section BiasAttackWitnesses

private theorem eq_univ_of_card_sub_one_add_one_le {Party : Type*} [Fintype Party]
    (iStar : Party) {S : Finset Party} (hS : Fintype.card Party - 1 + 1 ≤ S.card) :
    S = Finset.univ := by
  have : Nonempty Party := ⟨iStar⟩
  have hpos : 0 < Fintype.card Party := Fintype.card_pos
  have hle : S.card ≤ Fintype.card Party := Finset.card_le_univ S
  exact Finset.eq_univ_of_card S (by omega)

section GrindingXOR

variable {Party G Round : Type*} [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Fintype G]

/-- **Naive last-revealer XOR / sum beacon (`xorBeacon`)**: parties `i ≠ iStar` commit/reveal
values `pk i`, while the last revealer `iStar` chooses its contribution after observing the honest
prefix; `verifyOutput` checks only that non-last-revealer entries match `pk`. -/
@[expose] noncomputable def xorBeacon (iStar : Party) :
    ThresholdBeacon Party ({j : Party // j ≠ iStar} → G) Unit G Round G (Party → G) G where
  threshold := Fintype.card Party - 1
  keyGen := (PMF.uniformOfFintype (Party → G)).map fun z =>
    { pk := fun i => z i.val
      vk := fun _ => ()
      sk := z }
  partialEval sk_i _ := sk_i
  verifyPartial _ _ _ _ := True
  combine S σ i := if hi : i ∈ S then σ ⟨i, hi⟩ else 0
  verifyOutput pk _ contrib := ∀ i : {j : Party // j ≠ iStar}, contrib i.val = pk i
  extractOutput contrib := ∑ i : Party, contrib i

/-- `xorBeacon` is complete: honest full-coalition reveals pass `verifyOutput` on
`Finset.univ`. -/
theorem xorBeacon_complete (iStar : Party) :
    (xorBeacon (G := G) (Round := Round) iStar).Complete := by
  intro setup hsetup r
  rw [xorBeacon, PMF.mem_support_map_iff] at hsetup
  rcases hsetup with ⟨z, -, rfl⟩
  refine ⟨fun _ => trivial, fun S hS i => ?_⟩
  have hS_univ : S = Finset.univ := eq_univ_of_card_sub_one_add_one_le iStar hS
  subst hS_univ
  simp [ThresholdBeacon.honestProof, xorBeacon]

/-- **Last-revealer grinding attacker**: reads ONLY the public honest prefix `setup.pk` (never
`setup.sk`), computes `Y = ∑ j : {j // j ≠ iStar}, setup.pk j`, and sets its own contribution to
`target - Y` so the combined sum equals `target` deterministically while passing `verifyOutput`. -/
@[expose] noncomputable def lastRevealerGrindingAttacker (iStar : Party) (target : G) :
    KeySetup Party ({j : Party // j ≠ iStar} → G) Unit G → PMF (Party → G) :=
  fun setup =>
    PMF.pure fun i =>
      if hi : i = iStar then target - ∑ j : {j : Party // j ≠ iStar}, setup.pk j
      else setup.pk ⟨i, hi⟩

private theorem xorBeacon_honest_sum_uniform (iStar : Party) :
    (PMF.uniformOfFintype (Party → G)).map (fun z : Party → G => ∑ i : Party, z i) =
      PMF.uniformOfFintype G := by
  let f : (Party → G) →+ G :=
    { toFun := fun z => ∑ i : Party, z i
      map_zero' := by simp
      map_add' := fun _ _ => Finset.sum_add_distrib }
  have hf : Function.Surjective f := fun y =>
    ⟨Pi.single iStar y, by simp [f]⟩
  exact Probability.PMF.uniformOfFintype_map_addHom f hf

/-- Honest `xorBeacon` output distribution is uniform on `G`. -/
theorem xorBeacon_honestBeaconGame_eq_uniform (iStar : Party) (r : Round) (P : G → Bool) :
    (xorBeacon (G := G) (Round := Round) iStar).honestBeaconGame Finset.univ r P =
      (PMF.uniformOfFintype G).map P := by
  simp only [ThresholdBeacon.honestBeaconGame, ThresholdBeacon.honestProof, xorBeacon,
    Finset.mem_univ, ↓reduceDIte, PMF.map_comp]
  rw [show ((fun setup : KeySetup Party ({j : Party // j ≠ iStar} → G) Unit G =>
        P (∑ i : Party, setup.sk i)) ∘ fun z : Party → G => ⟨fun i => z i.val, fun _ => (), z⟩) =
      P ∘ (fun z : Party → G => ∑ i : Party, z i) from rfl,
    ← PMF.map_comp, xorBeacon_honest_sum_uniform iStar]

/-- **Checked last-revealer grinding attack (`Game.succProbability = 1`)**: for any `target` with
`P target = true`, `lastRevealerGrindingAttacker` forces `P(output) = true` with probability `1`. -/
theorem xorBeacon_grinding_succProbability_eq_one (iStar : Party) (r : Round) (P : G → Bool)
    {target : G} (htarget : P target = true) :
    Game.succProbability
        ((xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame Finset.univ r P
          (lastRevealerGrindingAttacker iStar target)) = 1 ∧
      Pr[(xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame Finset.univ r P
          (lastRevealerGrindingAttacker iStar target)] = 1 := by
  have hgame : (xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame Finset.univ r P
        (lastRevealerGrindingAttacker iStar target) = PMF.pure true := by
    classical
    unfold ThresholdBeacon.beaconBiasGame ThresholdBeacon.honestProof xorBeacon
      lastRevealerGrindingAttacker
    simp only [PMF.bind_map, PMF.pure_map, Function.comp_def]
    have hfun : ∀ z : Party → G,
        P (if ∀ i : {j : Party // j ≠ iStar},
              (if hi : i.val = iStar then target - ∑ j : {j : Party // j ≠ iStar}, z j.val
                else z i.val) = z i.val then
            ∑ i : Party, (if hi : i = iStar then target - ∑ j : {j : Party // j ≠ iStar}, z j.val
              else z i)
          else ∑ i : Party, if hi : i ∈ Finset.univ then z i else 0) = true := by
      intro z
      have hver : ∀ i : {j : Party // j ≠ iStar},
          (if hi : i.val = iStar then target - ∑ j : {j : Party // j ≠ iStar}, z j.val
            else z i.val) = z i.val := fun i => by simp [i.property]
      have hsum : ∑ i : Party,
          (if hi : i = iStar then target - ∑ j : {j : Party // j ≠ iStar}, z j.val
            else z i) = target := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
        simp only [↓reduceDIte]
        have her : (∑ j ∈ Finset.univ.erase iStar,
            if hj : j = iStar then target - ∑ k : {k : Party // k ≠ iStar}, z k.val else z j) =
            ∑ j : {j : Party // j ≠ iStar}, z j.val := by
          have hsub : (∑ j ∈ Finset.univ.erase iStar,
              if hj : j = iStar then target - ∑ k : {k : Party // k ≠ iStar}, z k.val else z j) =
              ∑ j ∈ Finset.univ.erase iStar, z j :=
            Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hsub]
          exact Finset.sum_subtype (Finset.univ.erase iStar) (fun _ => by simp) z
        rw [her, sub_add_cancel]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hver), hsum, htarget]
    simp_rw [hfun]
    exact PMF.bind_const _ _
  rw [hgame]
  exact ⟨by simp [Game.succProbability], by simp⟩

/-- **Checked last-revealer steering witness (`Game.advantage = 1`)**: when `P y₁ = true` and
`P y₀ = false`, the last revealer steers the beacon between `Pr = 1` and `Pr = 0`, achieving
exact `beaconSteeringAdvantage = 1`. -/
theorem xorBeacon_grinding_steeringAdvantage_eq_one (iStar : Party) (r : Round) (P : G → Bool)
    {y₁ y₀ : G} (hy₁ : P y₁ = true) (hy₀ : P y₀ = false) :
    (xorBeacon (G := G) (Round := Round) iStar).beaconSteeringAdvantage Finset.univ r P
      (lastRevealerGrindingAttacker iStar y₁) (lastRevealerGrindingAttacker iStar y₀) = 1 := by
  have h1 := (xorBeacon_grinding_succProbability_eq_one (Round := Round) iStar r P hy₁).1
  have h0_not := (xorBeacon_grinding_succProbability_eq_one (Round := Round) iStar r
    (fun y => !(P y)) (target := y₀) (by simp [hy₀])).1
  have hmap : (xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame Finset.univ r
      (fun y => !(P y)) (lastRevealerGrindingAttacker iStar y₀) =
      ((xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame Finset.univ r P
        (lastRevealerGrindingAttacker iStar y₀)).map Bool.not := by
    classical
    simp [ThresholdBeacon.beaconBiasGame, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hmap, Game.succProbability_not, Game.failProbability_eq] at h0_not
  have h0 : Game.succProbability ((xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame
      Finset.univ r P (lastRevealerGrindingAttacker iStar y₀)) = 0 := by
    have hadd := (tsub_eq_iff_eq_add_of_le (Game.succProbability_le_one _)).mp h0_not
    simpa using hadd.symm
  apply NNReal.coe_injective
  rw [ThresholdBeacon.beaconSteeringAdvantage, Game.coe_advantage, h1, h0]
  norm_num

/-- For any balanced predicate `P` on `G`, `lastRevealerGrindingAttacker` raises `Pr[P = true]`
from `1 / 2` to `1`, achieving `beaconBiasAdvantage = 1 / 2`. -/
theorem xorBeacon_grinding_biasAdvantage_balanced (iStar : Party) (r : Round) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y : G => P y = true).card = Fintype.card G)
    {y₁ : G} (hy₁ : P y₁ = true) :
    Pr[(xorBeacon (G := G) (Round := Round) iStar).beaconBiasGame Finset.univ r P
        (lastRevealerGrindingAttacker iStar y₁)] = 1 ∧
      Pr[(xorBeacon (G := G) (Round := Round) iStar).honestBeaconGame Finset.univ r P] = 1 / 2 ∧
      (xorBeacon (G := G) (Round := Round) iStar).beaconBiasAdvantage Finset.univ r P
        (lastRevealerGrindingAttacker iStar y₁) = 1 / 2 := by
  have h1 := (xorBeacon_grinding_succProbability_eq_one (Round := Round) iStar r P hy₁).2
  have hunif : Pr[(xorBeacon (G := G) (Round := Round) iStar).honestBeaconGame Finset.univ r P] =
      1 / 2 := by
    rw [xorBeacon_honestBeaconGame_eq_uniform, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    change ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal = 1 / 2
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    have hcard : ((Finset.univ.filter fun y : G => y ∈ {y | P y = true}).card : ℝ) =
        (Fintype.card G : ℝ) / 2 := by
      have hbalR : 2 * ((Finset.univ.filter fun y : G => P y = true).card : ℝ) =
          (Fintype.card G : ℝ) := by exact_mod_cast hbal
      simpa using (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by linarith)
    rw [hcard]
    field_simp
  refine ⟨h1, hunif, ?_⟩
  apply NNReal.coe_injective
  rw [ThresholdBeacon.coe_beaconBiasAdvantage, h1, hunif]
  norm_num

/-- `xorBeacon` is not unique whenever `G` is nontrivial (`∃ x : G, x ≠ 0`). -/
theorem xorBeacon_not_unique (iStar : Party) (r : Round) {x : G} (hx : x ≠ 0) :
    ¬ (xorBeacon (G := G) (Round := Round) iStar).Unique := by
  intro huniq
  have heq := huniq (fun _ => 0) r (fun _ => 0) (Pi.single iStar x)
    (fun _ => rfl) (fun i => by simp [i.property])
  simp only [xorBeacon, Finset.sum_const_zero, Finset.sum_pi_single', Finset.mem_univ,
    ↓reduceIte] at heq
  exact hx heq.symm

end GrindingXOR

section RushingAbortXOR

variable {F Party G Round : Type*} [Ring F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G]

/-- **Commit-reveal XOR beacon with last-revealer abort (`abortableXorBeacon`)**: every party
commits to `A₀ i = z_i • g`; honest execution combines all `Party` values (`∑ i, A₀ i`), while
a rushing last revealer `iStar` may either reveal or abort (leaving the honest prefix
`∑ i ∈ univ.erase iStar, A₀ i`). -/
@[expose] noncomputable def abortableXorBeacon (g : G) (iStar : Party) :
    ThresholdBeacon Party (Party → G) Unit F Round G G G where
  threshold := Fintype.card Party - 1
  keyGen := (PMF.uniformOfFintype (Party → F)).map fun z =>
    { pk := fun i => z i • g
      vk := fun _ => ()
      sk := z }
  partialEval sk_i _ := sk_i • g
  verifyPartial _ _ _ _ := True
  combine S σ := ∑ i : S, σ i
  verifyOutput pk _ out :=
    out = DKG.GJKR.jointPublicKey pk Finset.univ ∨
      out = DKG.GJKR.jointPublicKey pk (Finset.univ.erase iStar)
  extractOutput := id

/-- **Rushing last-revealer abort attacker**: reveals iff the full sum satisfies `P`, and aborts
(leaving the honest-only prefix) otherwise. -/
@[expose] noncomputable def rushingAbortBeaconAttacker (iStar : Party) (P : G → Bool) :
    KeySetup Party (Party → G) Unit F → PMF G :=
  fun setup =>
    PMF.pure <|
      if P (DKG.GJKR.jointPublicKey setup.pk Finset.univ) = true then
        DKG.GJKR.jointPublicKey setup.pk Finset.univ
      else
        DKG.GJKR.jointPublicKey setup.pk (Finset.univ.erase iStar)

private theorem abortableXorBeacon_rushing_dist_eq (g : G)
    (hg : Function.Surjective fun a : F => a • g) (iStar : Party)
    (hH : (Finset.univ.erase iStar).Nonempty) (r : Round) (P : G → Bool) :
    (abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame Finset.univ r P
        (rushingAbortBeaconAttacker iStar P) =
      (DKG.GJKR.rushingBiasKeyDist F g P).map P := by
  classical
  rw [← DKG.GJKR.rushingJointPublicKeyDist_eq g hg P iStar hH, PMF.map_comp]
  unfold ThresholdBeacon.beaconBiasGame abortableXorBeacon rushingAbortBeaconAttacker
  simp only [PMF.bind_map, PMF.pure_map, Function.comp_def, id_eq]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext z
  dsimp only [Function.comp_def]
  by_cases hP : P (DKG.GJKR.jointPublicKey (fun i => z i • g) Finset.univ) = true <;>
    simp [hP]

/-- **Checked rushing-abort bias formula (`2p - p²`)**: directly reuses
`DKG.GJKR.rushingBias_prob_eq` to show a selectively aborting last revealer biases any predicate
of density `p` to `Pr = 2p - p²`. -/
theorem abortableXorBeacon_rushingAbort_prob_eq (g : G)
    (hg : Function.Surjective fun a : F => a • g) (iStar : Party)
    (hH : (Finset.univ.erase iStar).Nonempty) (r : Round) (P : G → Bool) :
    Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame Finset.univ r P
        (rushingAbortBeaconAttacker iStar P)] =
      2 * ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) -
        ((Finset.univ.filter fun y : G => P y = true).dens : ℝ) ^ 2 := by
  rw [abortableXorBeacon_rushing_dist_eq g hg iStar hH r P, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  exact DKG.GJKR.rushingBias_prob_eq g hg P

/-- **Checked rushing-abort attack on balanced predicates (`3 / 4` vs `1 / 2`, advantage `1 / 4`)**:
directly reuses `DKG.GJKR.rushingBias_balanced` and `DKG.GJKR.honestSum_uniform`. -/
theorem abortableXorBeacon_rushingAbort_balanced (g : G)
    (hg : Function.Surjective fun a : F => a • g) (iStar : Party)
    (hH : (Finset.univ.erase iStar).Nonempty) (r : Round) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y : G => P y = true).card = Fintype.card G) :
    Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame Finset.univ r P
        (rushingAbortBeaconAttacker iStar P)] = 3 / 4 ∧
      Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).honestBeaconGame Finset.univ r P] =
        1 / 2 ∧
      (abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasAdvantage Finset.univ r P
        (rushingAbortBeaconAttacker iStar P) = 1 / 4 := by
  obtain ⟨hrush, hunif⟩ := DKG.GJKR.rushingBias_balanced (F := F) g hg P hbal
  have hprob : ∀ μ : PMF G, Pr[μ.map P] = (μ.toOuterMeasure {y | P y = true}).toReal := by
    intro μ
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hr : Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).beaconBiasGame Finset.univ r P
      (rushingAbortBeaconAttacker iStar P)] = 3 / 4 := by
    rw [abortableXorBeacon_rushing_dist_eq g hg iStar hH r P, hprob, hrush]
  have hhon_dist : (abortableXorBeacon (F := F) (Round := Round) g iStar).honestBeaconGame
      Finset.univ r P = (PMF.uniformOfFintype G).map P := by
    simp only [ThresholdBeacon.honestBeaconGame, ThresholdBeacon.honestProof, abortableXorBeacon,
      PMF.map_comp, Function.comp_def, id_eq]
    have hsum : (PMF.uniformOfFintype (Party → F)).map
        (fun z => ∑ i : ↥(Finset.univ : Finset Party), z i.val • g) =
        PMF.uniformOfFintype G := by
      let e : (Party → F) ≃ (↥(Finset.univ : Finset Party) → F) :=
        { toFun := fun z i => z i.val
          invFun := fun z i => z ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← DKG.GJKR.honestSum_uniform g hg ⟨iStar, Finset.mem_univ iStar⟩]
      relabel_uniform e with z
    rw [show (fun x : Party → F => P (∑ i : ↥(Finset.univ : Finset Party), x i.val • g)) =
        P ∘ (fun z : Party → F => ∑ i : ↥(Finset.univ : Finset Party), z i.val • g) from rfl,
      ← PMF.map_comp, hsum]
  have hu : Pr[(abortableXorBeacon (F := F) (Round := Round) g iStar).honestBeaconGame
      Finset.univ r P] = 1 / 2 := by
    rw [hhon_dist, hprob, hunif]
  refine ⟨hr, hu, ?_⟩
  apply NNReal.coe_injective
  rw [ThresholdBeacon.coe_beaconBiasAdvantage, hr, hu]
  norm_num

omit [Fintype G] in
/-- `abortableXorBeacon` is complete: honest full-coalition reveals pass `verifyOutput` via the
full-sum branch `DKG.GJKR.jointPublicKey setup.pk Finset.univ`. -/
theorem abortableXorBeacon_complete (g : G) (iStar : Party) :
    (abortableXorBeacon (F := F) (Round := Round) g iStar).Complete := by
  intro setup hsetup r
  rw [abortableXorBeacon, PMF.mem_support_map_iff] at hsetup
  rcases hsetup with ⟨z, -, rfl⟩
  refine ⟨fun _ => trivial, fun S hS => ?_⟩
  have hS_univ : S = Finset.univ := eq_univ_of_card_sub_one_add_one_le iStar hS
  subst hS_univ
  left
  simp [ThresholdBeacon.honestProof, abortableXorBeacon, DKG.GJKR.jointPublicKey]

omit [Fintype G] in
/-- `abortableXorBeacon` is NOT unique whenever `G` is nontrivial (`∃ x : G, x ≠ 0`): the full sum
and the aborted prefix differ by `x` for `pk := Pi.single iStar x`. -/
theorem abortableXorBeacon_not_unique (g : G) (iStar : Party) (r : Round) {x : G} (hx : x ≠ 0) :
    ¬ (abortableXorBeacon (F := F) (Round := Round) g iStar).Unique := by
  intro huniq
  let pk : Party → G := Pi.single iStar x
  have hfull : (abortableXorBeacon (F := F) (Round := Round) g iStar).verifyOutput pk r
      (DKG.GJKR.jointPublicKey pk Finset.univ) := Or.inl rfl
  have habort : (abortableXorBeacon (F := F) (Round := Round) g iStar).verifyOutput pk r
      (DKG.GJKR.jointPublicKey pk (Finset.univ.erase iStar)) := Or.inr rfl
  have heq := huniq pk r _ _ hfull habort
  simp only [abortableXorBeacon, id_eq, DKG.GJKR.jointPublicKey, pk] at heq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)] at heq
  have hzero : ∑ i ∈ Finset.univ.erase iStar, (Pi.single iStar x : Party → G) i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [Pi.single_eq_same, hzero, add_zero] at heq
  exact hx heq

end RushingAbortXOR

section NonUniqueProofWitness

/-- **Non-unique proof beacon (`nonUniqueBeacon`)**: honest execution outputs `false`, but
`verifyOutput` accepts both `false` and `true` for the same `(pk, r)`, allowing an adversary to
achieve `Game.succProbability = 1` AND `beaconBiasAdvantage = 1`. -/
@[expose] noncomputable def nonUniqueBeacon :
    ThresholdBeacon Unit Unit Unit Unit Unit Bool Bool Bool where
  threshold := 0
  keyGen := PMF.pure ⟨(), fun _ => (), fun _ => ()⟩
  partialEval _ _ := false
  verifyPartial _ _ _ _ := True
  combine _ _ := false
  verifyOutput _ _ _ := True
  extractOutput := id

/-- Adversary attacking `nonUniqueBeacon` by outputting the alternate valid proof `true`. -/
@[expose] noncomputable def nonUniqueFlipAttacker :
    KeySetup Unit Unit Unit Unit → PMF Bool :=
  fun _ => PMF.pure true

/-- **Checked non-unique beacon attack (`Game.succProbability = 1`, `beaconBiasAdvantage = 1`,
`beaconSteeringAdvantage = 1`)**. -/
theorem nonUniqueBeacon_biasAdvantage_eq_one :
    Game.succProbability (nonUniqueBeacon.beaconBiasGame Finset.univ () id nonUniqueFlipAttacker) =
        1 ∧
      Pr[nonUniqueBeacon.beaconBiasGame Finset.univ () id nonUniqueFlipAttacker] = 1 ∧
      nonUniqueBeacon.beaconBiasAdvantage Finset.univ () id nonUniqueFlipAttacker = 1 ∧
      nonUniqueBeacon.beaconSteeringAdvantage Finset.univ () id nonUniqueFlipAttacker
        (fun _ => PMF.pure false) = 1 := by
  have hatt : nonUniqueBeacon.beaconBiasGame Finset.univ () id nonUniqueFlipAttacker =
      PMF.pure true := by
    classical
    simp [ThresholdBeacon.beaconBiasGame, nonUniqueBeacon, nonUniqueFlipAttacker]
  have hhon : nonUniqueBeacon.honestBeaconGame Finset.univ () id = PMF.pure false := by
    simp [ThresholdBeacon.honestBeaconGame, ThresholdBeacon.honestProof, nonUniqueBeacon]
  have hzero : nonUniqueBeacon.beaconBiasGame Finset.univ () id (fun _ => PMF.pure false) =
      PMF.pure false := by
    classical
    simp [ThresholdBeacon.beaconBiasGame, nonUniqueBeacon]
  rw [ThresholdBeacon.beaconBiasAdvantage, ThresholdBeacon.beaconSteeringAdvantage, hatt, hhon,
    hzero, Game.advantage_pure_false]
  exact ⟨by simp [Game.succProbability], by simp, by simp [Game.succProbability],
    by simp [Game.succProbability]⟩

end NonUniqueProofWitness

end BiasAttackWitnesses

end Cslib.Crypto.Protocols.Threshold.Beacon
