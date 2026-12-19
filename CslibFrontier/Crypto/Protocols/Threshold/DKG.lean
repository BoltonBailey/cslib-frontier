/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.UniformRelabel

/-!
# Distributed Key Generation: Simulation Security Game and Static `Π_sdkg` Core

This module formalizes a simulation-based Distributed Key Generation (DKG) security game and
predicate motivated by Attack Game 22.7 and Definition 22.16 of [BonehShoup2023], together with a
concrete non-rushing, fixed-qualified-set intermediate step toward the two-phase Pedersen/Feldman
DKG core `Π_sdkg` (Theorem 22.12), tracked in `#5684`:

1. **Simulation-based DKG security game and predicate (`realGame`, `idealGame`, `dkgAdvantage`,
   `PerfectlySecure`):**
   A trusted dealer `keyGen : IdealKeyGen Party PK VK SK` samples `(pk, vk, sk)` (`KeyGenOutput`).
   For a static corrupt coalition `C : Finset Party` of size at most `threshold`, Experiment 0
   (`realGame`) runs a distinguisher on the joint outcome `(view, honest)` of a real execution
   `realExec C adv`, while Experiment 1 (`idealGame`) samples `out ← keyGen`, passes only the
   corrupt view `out.corruptView C = (out.pk, out.vk, {out.sk c}_{c ∈ C})` to a simulator `sim`,
   and runs the distinguisher on `(simView, out.honestOutputs C)`. We prove:
   - `dkgAdvantage_eq_zero_iff`: vanishing advantage against every distinguisher is equivalent to
     exact equality of real and ideal joint distributions.
   - `succProbability_disagreement_eq_dkgAdvantage` and `honest_agree_of_eq`: the probability that
     two honest parties disagree on `(pk, vk)` equals the advantage of `disagreementDistinguisher`,
     and vanishes under exact simulation.

2. **Discrete-log key generation (`dlKeyGen`):**
   Over any field `F` acting on an additive group `[AddCommGroup G] [Module F G]` with generator
   `g : G`, `dlKeyGen params g` samples a uniform Shamir sharing `(secret, r)` and outputs
   `pk = secret • g`, `vk i = share params r secret i • g`, and `sk i = share params r secret i`
   (`dlKeyGen_support_lagrange_vk_eq_pk`). Monomial-commitment interpolation from `pk` and
   `{vk l}_{l ∈ L}` is provided directly by `Shamir.Feldman.interpCoeffCommit` and
   `Shamir.Feldman.interpCoeffCommit_eq_coeff_smul`.

3. **Two-phase `Π_sdkg` non-rushing intermediate step (`DealerCoins`, `DealerBroadcast`,
   `sdkgStaticRealExec`, `sdkgStaticSimulator`, `sdkgStaticRealExec_eq_idealExecution`,
   `sdkgStatic_perfectlySecure`):**
   Reusing `Pedersen.commit` and `Feldman.commit` / `Feldman.evalCommit` from
   `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen` and `Shamir.Feldman`, each
   dealer `j` holds secret polynomial coins `(secret, secretTail)` and Pedersen blinding coins
   `(blind, blindTail)`, broadcasts Phase-1 Pedersen commitments and Phase-2 Feldman commitments,
   and gives each corrupt party `c ∈ C` its secret and blinding shares. Whenever the fixed
   qualified dealer set `Q` contains at least one honest dealer `hStar ∈ Q \ C` and the adversary
   supplies fixed non-rushing honest-format polynomials in `Q ∩ C`, `sdkgStaticSimulator`
   reproduces the exact joint distribution from `out.corruptView C` alone
   (`sdkgStaticRealExec_eq_idealExecution`), yielding `PerfectlySecure` when `Q = Finset.univ`
   (`sdkgStatic_perfectlySecure`).

4. **Malicious non-rushing dealers with complaint-based disqualification (`DealerMessages`,
   `DealerMessages.Accepted`, `qualified`, `sdkgNonRushingDisqualRealExec`,
   `sdkgNonRushingDisqualSimulator`, `sdkgNonRushingDisqualRealExec_eq_idealExecution`,
   `sdkgNonRushingDisqual_perfectlySecure`):**
   Corrupt dealers send arbitrary broadcasts and shares, fixed before the honest dealers' messages.
   Each honest party checks its shares from every dealer against the Phase-1 Pedersen and the
   Phase-2 Feldman commitments, and a dealer about whom some honest party complains is
   disqualified. The qualified set `QUAL` is therefore computed from the messages instead of being
   fixed. For `g ≠ 0` and honest parties forming an authorized set, a dealer that every honest
   party accepts is bound to one polynomial (`Feldman.existsUnique_poly_of_verified`), and
   `sdkgNonRushingDisqualSimulator` reproduces the exact joint distribution from `out.corruptView C`
   (`sdkgNonRushingDisqualRealExec_eq_idealExecution`). Under an honest majority
   `2 * params.threshold < Fintype.card Party` this gives `PerfectlySecure`
   (`sdkgNonRushingDisqual_perfectlySecure`).

## Scope

This module targets the open Chapter 22 DKG items tracked in `#5684`:

* **Source verification status:** Attributions to Attack Game 22.7 / Definition 22.16 (Chapter 22
  index: printed p. 964 / PDF p. 978) and `Π_sdkg` / Theorem 22.12 (printed p. 969 / PDF p. 983)
  in `[BonehShoup2023]` follow the Chapter 22 index in `#5684` rather than direct PDF verification;
  no `register_result` entry is claimed here.
* **Simulation game:** Formalized over `PMF` for static corrupt coalitions `C` with
  `C.card ≤ threshold`, without asymptotic PPT certificates (`#4894`). Abortable protocols can
  instantiate `PK`/`VK`/`SK` with `Option`.
* **Non-rushing, fixed-qualified-set step vs. full malicious `Π_sdkg`:** `sdkgStaticRealExec`
  fixes `Adv C := {j // j ∈ Q ∩ C} → DealerCoins params`, so corrupt dealers commit to
  honest-format polynomials before seeing any honest Phase-1 messages and cannot rush, equivocate,
  or abort. Consequently, `sdkgStaticRealExec_eq_idealExecution` and `sdkgStatic_perfectlySecure`
  hold unconditionally (even for `g = 0, h = 0`) without Pedersen hiding or discrete-log binding.
  Adaptive selection of `Q` after Phase 1, interactive complaint/recovery rounds, and
  discrete-log binding reductions for Theorem 22.12 remain open in `#5684`.
* **Complaint step vs. full `Π_sdkg`:** `sdkgNonRushingDisqualRealExec` lets corrupt dealers
  deviate arbitrarily but not rush: their messages are fixed before the honest dealers'. A dealer
  is disqualified as soon as one honest party's Pedersen or Feldman check fails. `Π_sdkg` instead
  lets the dealer answer a complaint by broadcasting the disputed share, and reconstructs a
  qualified dealer whose Phase-2 commitments fail. Those response and recovery rounds, rushing
  adversaries, and dishonest majorities stay open in `#5684`. The result needs no hardness
  assumption: binding comes from the Feldman checks of at least `params.threshold + 1` honest
  parties and `g ≠ 0`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.DKG.KeyGenOutput`,
  `Cslib.Crypto.Protocols.Threshold.DKG.HonestOutput`,
  `Cslib.Crypto.Protocols.Threshold.DKG.CorruptKeyView`,
  `Cslib.Crypto.Protocols.Threshold.DKG.JointOutcome`: structured outputs for the DKG game.
* `Cslib.Crypto.Protocols.Threshold.DKG.idealExecution`,
  `Cslib.Crypto.Protocols.Threshold.DKG.realGame`,
  `Cslib.Crypto.Protocols.Threshold.DKG.idealGame`,
  `Cslib.Crypto.Protocols.Threshold.DKG.dkgAdvantage`,
  `Cslib.Crypto.Protocols.Threshold.DKG.PerfectlySecure`,
  `Cslib.Crypto.Protocols.Threshold.DKG.disagreementDistinguisher`: real/ideal DKG experiments,
  advantage, security predicate, and honest-disagreement distinguisher.
* `Cslib.Crypto.Protocols.Threshold.DKG.dlKeyGenOf`,
  `Cslib.Crypto.Protocols.Threshold.DKG.dlKeyGen`: ideal discrete-log threshold key generator.
* `Cslib.Crypto.Protocols.Threshold.DKG.DealerCoins`,
  `Cslib.Crypto.Protocols.Threshold.DKG.DealerBroadcast`,
  `Cslib.Crypto.Protocols.Threshold.DKG.DealerCorruptShares`,
  `Cslib.Crypto.Protocols.Threshold.DKG.SDKGView`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStaticRealExec`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStaticSimulator`: two-phase `Π_sdkg` non-rushing
  core model, real execution, and simulator.
* `Cslib.Crypto.Protocols.Threshold.DKG.DealerMessages`,
  `Cslib.Crypto.Protocols.Threshold.DKG.DealerMessages.Accepted`,
  `Cslib.Crypto.Protocols.Threshold.DKG.qualified`,
  `Cslib.Crypto.Protocols.Threshold.DKG.SDKGNonRushingDisqualFullView`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgNonRushingDisqualRealExec`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgNonRushingDisqualSimulator`: dealer messages, share
  checks, qualified set, adversary view, real execution with malicious non-rushing dealers and
  complaint-based disqualification, and simulator.

## Main results

* `Cslib.Crypto.Protocols.Threshold.DKG.dkgAdvantage_eq_zero_iff`: zero advantage for all
  distinguishers iff the real and ideal joint distributions coincide.
* `Cslib.Crypto.Protocols.Threshold.DKG.succProbability_disagreement_eq_dkgAdvantage`,
  `Cslib.Crypto.Protocols.Threshold.DKG.honest_agree_of_eq`: honest disagreement probability equals
  the advantage of `disagreementDistinguisher`, and vanishes under exact simulation.
* `Cslib.Crypto.Protocols.Threshold.DKG.dlKeyGen_support_lagrange_vk_eq_pk`: Lagrange
  reconstruction of `pk`.
* `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStaticRealExec_eq_idealExecution`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStatic_perfectlySecure`: non-rushing,
  fixed-qualified-set, consistent-input intermediate simulation step toward Theorem 22.12.
* `Cslib.Crypto.Protocols.Threshold.DKG.sdkgNonRushingDisqualRealExec_eq_idealExecution`,
  `Cslib.Crypto.Protocols.Threshold.DKG.sdkgNonRushingDisqual_perfectlySecure`: exact simulation
  and perfect security with malicious non-rushing dealers and complaint-based disqualification, for
  `g ≠ 0` and an honest majority.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 22.7, Definition 22.16 (printed p. 964 / PDF p. 978),
  and Theorem 22.12 / `Π_sdkg` (printed p. 969 / PDF p. 983); locators attributed via `#5684`
  (unverified directly).
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991].
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.DKG

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability.PMF
open Finset
open scoped ENNReal NNReal

/-! ### Simulation-Based DKG Security Game and Predicate -/

section GameAndDefinition

/-- Full output of a trusted-dealer key-generation algorithm `G()` for a threshold scheme:
joint public key `pk`, public verification key(s) `vk`, and per-party secret shares `sk`. -/
structure KeyGenOutput (Party PK VK SK : Type*) where
  /-- Joint public key generated by the dealer. -/
  pk : PK
  /-- Public verification key data (e.g., per-party verification key shares `Party → G`). -/
  vk : VK
  /-- Secret key share assigned to each party. -/
  sk : Party → SK

/-- Local output `(pk, vk, sk)` produced by a single honest party at the end of a DKG run. -/
structure HonestOutput (PK VK SK : Type*) where
  /-- Public key output by the honest party. -/
  pk : PK
  /-- Verification key data output by the honest party. -/
  vk : VK
  /-- Secret key share output by the honest party. -/
  sk : SK

/-- Portion of `KeyGenOutput` given to the simulator in the ideal DKG experiment: the public keys
`(pk, vk)` and only the secret shares of the statically corrupted coalition `C`. -/
structure CorruptKeyView (Party PK VK SK : Type*) (C : Finset Party) where
  /-- Joint public key from the ideal dealer. -/
  pk : PK
  /-- Verification key data from the ideal dealer. -/
  vk : VK
  /-- Secret shares restricted to the corrupted coalition `C`. -/
  shares : C → SK

/-- Extract the honest parties' outputs `{(pk, vk, sk_i)}_{i ∉ C}` from a trusted-dealer output. -/
@[expose] def KeyGenOutput.honestOutputs {Party PK VK SK : Type*}
    (out : KeyGenOutput Party PK VK SK) (C : Finset Party) :
    {i : Party // i ∉ C} → HonestOutput PK VK SK :=
  fun i => ⟨out.pk, out.vk, out.sk i.val⟩

/-- Extract the simulator's input `(pk, vk, {sk_c}_{c ∈ C})` from a trusted-dealer output. -/
@[expose] def KeyGenOutput.corruptView {Party PK VK SK : Type*}
    (out : KeyGenOutput Party PK VK SK) (C : Finset Party) :
    CorruptKeyView Party PK VK SK C :=
  ⟨out.pk, out.vk, fun c => out.sk c.val⟩

/-- Joint experiment outcome seen by the distinguisher: the adversary's (or simulator's) output
view paired with every honest party's local output. -/
@[ext] structure JointOutcome (Party PK VK SK View : Type*) (C : Finset Party) where
  /-- Output view produced by the adversary (real world) or simulator (ideal world). -/
  view : View
  /-- Local outputs of all honest parties `i ∉ C`. -/
  honest : {i : Party // i ∉ C} → HonestOutput PK VK SK

/-- Trusted-dealer key-generation distribution `G()`. -/
abbrev IdealKeyGen (Party PK VK SK : Type*) :=
  PMF (KeyGenOutput Party PK VK SK)

/-- Real-world DKG execution returning the joint distribution of the adversary's output view and
all honest parties' outputs for a static corrupt coalition `C` and adversary `adv : Adv C`. -/
abbrev RealExecution (Party PK VK SK : Type*) (Adv View : Finset Party → Type*) :=
  (C : Finset Party) → Adv C → PMF (JointOutcome Party PK VK SK (View C) C)

/-- Ideal-world simulator for static corrupt coalition `C`: maps `(pk, vk, {sk_c}_{c ∈ C})` to a
distribution over adversary views without seeing honest secret shares. -/
abbrev Simulator (Party PK VK SK View : Type*) (C : Finset Party) :=
  CorruptKeyView Party PK VK SK C → PMF View

/-- Randomized Boolean distinguisher on the joint outcome `(view, honest)`. -/
abbrev Distinguisher (Party PK VK SK View : Type*) (C : Finset Party) :=
  JointOutcome Party PK VK SK View C → PMF Bool

/-- Joint outcome distribution in the ideal DKG experiment (targeting Attack Game 22.7,
Experiment 1 of [BonehShoup2023]): draw `out ← keyGen`, run `sim` on `out.corruptView C`, and pair
the simulated view with `out.honestOutputs C`. -/
@[expose] noncomputable def idealExecution {Party PK VK SK View : Type*}
    (keyGen : IdealKeyGen Party PK VK SK) (C : Finset Party)
    (sim : Simulator Party PK VK SK View C) :
    PMF (JointOutcome Party PK VK SK View C) :=
  keyGen.bind fun out => (sim (out.corruptView C)).map fun v => ⟨v, out.honestOutputs C⟩

private theorem idealExecution_map_view {Party PK VK SK V W : Type*}
    (keyGen : IdealKeyGen Party PK VK SK) (C : Finset Party)
    (sim : Simulator Party PK VK SK V C) (f : V → W) :
    idealExecution keyGen C (fun target => (sim target).map f) =
      (idealExecution keyGen C sim).map fun o => ⟨f o.view, o.honest⟩ := by
  simp only [idealExecution, pmf_norm]

/-- Real-world DKG Boolean experiment (Experiment 0): run `realExec C adv` and feed the joint
outcome to `dist`. -/
@[expose] noncomputable def realGame {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (dist : Distinguisher Party PK VK SK (View C) C) : Game :=
  (realExec C adv).bind dist

/-- Ideal-world DKG Boolean experiment (Experiment 1): run `idealExecution keyGen C sim` and feed
the joint outcome to `dist`. -/
@[expose] noncomputable def idealGame {Party PK VK SK View : Type*}
    (keyGen : IdealKeyGen Party PK VK SK) (C : Finset Party)
    (sim : Simulator Party PK VK SK View C)
    (dist : Distinguisher Party PK VK SK View C) : Game :=
  (idealExecution keyGen C sim).bind dist

/-- Concrete distinguishing advantage between `realGame` and `idealGame`. -/
@[expose] noncomputable def dkgAdvantage {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (sim : Simulator Party PK VK SK (View C) C)
    (dist : Distinguisher Party PK VK SK (View C) C) : ℝ≥0 :=
  Game.advantage (realGame realExec C adv dist) (idealGame keyGen C sim dist)

/-- Vanishing DKG advantage against every distinguisher is equivalent to equality of the real and
ideal joint outcome distributions. -/
theorem dkgAdvantage_eq_zero_iff {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (sim : Simulator Party PK VK SK (View C) C) :
    (∀ dist, dkgAdvantage keyGen realExec C adv sim dist = 0) ↔
      realExec C adv = idealExecution keyGen C sim := by
  constructor
  · intro h
    ext outcome
    classical
    have hout := Game.advantage_eq_zero_iff.mp (h fun r => PMF.pure (decide (r = outcome)))
    simpa only [realGame, idealGame, bind_pure_decide_eq_apply_true'] using congrArg (· true) hout
  · intro h dist
    rw [dkgAdvantage, realGame, idealGame, h]
    exact Game.advantage_self _

/-- Distinguisher returning `true` iff honest parties `i₁` and `i₂` disagree on either `pk` or
`vk`. -/
@[expose] noncomputable def disagreementDistinguisher {Party PK VK SK View : Type*}
    [DecidableEq PK] [DecidableEq VK] {C : Finset Party}
    (i₁ i₂ : {i : Party // i ∉ C}) : Distinguisher Party PK VK SK View C :=
  fun outcome =>
    PMF.pure (decide ((outcome.honest i₁).pk ≠ (outcome.honest i₂).pk ∨
      (outcome.honest i₁).vk ≠ (outcome.honest i₂).vk))

private theorem idealGame_disagreement_eq_pure_false {Party PK VK SK View : Type*}
    [DecidableEq PK] [DecidableEq VK] (keyGen : IdealKeyGen Party PK VK SK)
    {C : Finset Party} (sim : Simulator Party PK VK SK View C)
    (i₁ i₂ : {i : Party // i ∉ C}) :
    idealGame keyGen C sim (disagreementDistinguisher i₁ i₂) = PMF.pure false := by
  simp only [idealGame, idealExecution, disagreementDistinguisher, KeyGenOutput.honestOutputs,
    pmf_norm, ne_eq, not_true_eq_false, or_self, decide_false, PMF.bind_const]

/-- **Honest agreement**: for any simulator `sim`, the probability that two honest parties
`i₁, i₂ ∉ C` disagree on `(pk, vk)` in the real execution equals the distinguishing advantage of
`disagreementDistinguisher i₁ i₂`. -/
theorem succProbability_disagreement_eq_dkgAdvantage {Party PK VK SK : Type*}
    {Adv View : Finset Party → Type*} [DecidableEq PK] [DecidableEq VK]
    (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) (C : Finset Party)
    (adv : Adv C) (sim : Simulator Party PK VK SK (View C) C)
    (i₁ i₂ : {i : Party // i ∉ C}) :
    Game.succProbability (realGame realExec C adv (disagreementDistinguisher i₁ i₂)) =
      dkgAdvantage keyGen realExec C adv sim (disagreementDistinguisher i₁ i₂) := by
  rw [dkgAdvantage, idealGame_disagreement_eq_pure_false, Game.advantage_pure_false]

/-- Under exact real/ideal equality, every outcome in the support of `realExec C adv` has all
honest parties agreeing on both `pk` and `vk`. -/
theorem honest_agree_of_eq {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    {keyGen : IdealKeyGen Party PK VK SK}
    {realExec : RealExecution Party PK VK SK Adv View} {C : Finset Party}
    {adv : Adv C} {sim : Simulator Party PK VK SK (View C) C}
    (h : realExec C adv = idealExecution keyGen C sim)
    {outcome : JointOutcome Party PK VK SK (View C) C}
    (hout : outcome ∈ (realExec C adv).support) (i₁ i₂ : {i : Party // i ∉ C}) :
    (outcome.honest i₁).pk = (outcome.honest i₂).pk ∧
      (outcome.honest i₁).vk = (outcome.honest i₂).vk := by
  rw [h, idealExecution, PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨out, _, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨_, _, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Concrete per-instance perfect DKG security: zero distinguishing advantage against every
distinguisher for every static corrupt coalition `C` with `C.card ≤ threshold`. -/
@[expose] def PerfectlySecure {Party PK VK SK : Type*} {Adv View : Finset Party → Type*}
    (threshold : ℕ) (keyGen : IdealKeyGen Party PK VK SK)
    (realExec : RealExecution Party PK VK SK Adv View) : Prop :=
  ∀ (C : Finset Party), C.card ≤ threshold → ∀ adv : Adv C,
    ∃ sim : Simulator Party PK VK SK (View C) C,
      ∀ dist : Distinguisher Party PK VK SK (View C) C,
        dkgAdvantage keyGen realExec C adv sim dist = 0

end GameAndDefinition

/-! ### Ideal Discrete-Log Key Generation and Monomial Commitment Interpolation -/

section DLKeyGen

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Deterministic discrete-log threshold key-generation output for a secret `secret : F` and
Shamir tail coefficients `r : Randomness params`, written additively in `G` with generator `g`. -/
@[expose] noncomputable def dlKeyGenOf (params : Params F Party) (g : G) (secret : F)
    (r : Randomness params) : KeyGenOutput Party G (Party → G) F where
  pk := secret • g
  vk := fun i => share params r secret i • g
  sk := share params r secret

/-- Ideal discrete-log threshold key generator: draws `(secret, r)` uniformly over
`F × Randomness params` and returns `dlKeyGenOf params g secret r`. -/
@[expose] noncomputable def dlKeyGen [Fintype F] (params : Params F Party) (g : G) :
    IdealKeyGen Party G (Party → G) F :=
  (uniformOfFintype (F × Randomness params)).map fun pair =>
    dlKeyGenOf params g pair.fst pair.snd

/-- For every output `out` in the support of `dlKeyGen params g` and every authorized coalition `S`,
Lagrange interpolation in the exponent combines `out.vk` on `S` into `out.pk`. -/
theorem dlKeyGen_support_lagrange_vk_eq_pk [Fintype F] (params : Params F Party) (g : G)
    {out : KeyGenOutput Party G (Party → G) F} (hout : out ∈ (dlKeyGen params g).support)
    {S : Finset Party} (hS : authorized params S) :
    ∑ i : S, Polynomial.lagrangeWeightAtZero (fun i : S => params.point i.val) i •
      out.vk i.val = out.pk := by
  rw [dlKeyGen, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨⟨secret, r⟩, _, rfl⟩
  exact sum_lagrangeWeightAtZero_smul_share_smul params r secret hS g

end DLKeyGen

/-! ### Two-Phase `Π_sdkg` Static-Dealer Core -/

section SDKG

private theorem threshold_le_card_univ {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) :
    params.threshold ≤ (Finset.univ : Finset Party).card := by
  rw [Finset.card_univ]
  exact le_of_lt params.threshold_lt_card

variable {F Party G : Type*} [Field F] [Fintype Party]

/-- Per-dealer random coins in the two-phase `Π_sdkg` protocol: a secret sharing polynomial
`(secret, secretTail)` and an independent Pedersen blinding polynomial `(blind, blindTail)`. -/
structure DealerCoins (params : Params F Party) where
  /-- Constant term `α_j` of dealer `j`'s secret sharing polynomial. -/
  secret : F
  /-- Higher-degree coefficients of the secret polynomial. -/
  secretTail : Randomness params
  /-- Constant term `β_j` of dealer `j`'s Phase-1 Pedersen blinding polynomial. -/
  blind : F
  /-- Higher-degree coefficients of the blinding polynomial. -/
  blindTail : Randomness params

noncomputable instance [Fintype F] (params : Params F Party) : Fintype (DealerCoins params) :=
  Fintype.ofEquiv ((F × Randomness params) × (F × Randomness params))
    { toFun := fun ((secret, secretTail), (blind, blindTail)) =>
        ⟨secret, secretTail, blind, blindTail⟩
      invFun := fun c => ((c.secret, c.secretTail), (c.blind, c.blindTail))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

instance (params : Params F Party) : Nonempty (DealerCoins params) :=
  ⟨⟨0, 0, 0, 0⟩⟩

/-- Public two-phase broadcast published by one dealer in `Π_sdkg`: Phase-1 Pedersen coefficient
commitments and Phase-2 Feldman coefficient commitments. -/
@[ext] structure DealerBroadcast (params : Params F Party) (G : Type*) where
  /-- Phase-1 Pedersen commitments `C_{j,k} = α_{j,k} • g + β_{j,k} • h`. -/
  phase1 : Fin (params.threshold + 1) → G
  /-- Phase-2 Feldman commitments `A_{j,k} = α_{j,k} • g`. -/
  phase2 : Fin (params.threshold + 1) → G

/-- Private shares received by the corrupted coalition `C` from one dealer in `Π_sdkg`. -/
@[ext] structure DealerCorruptShares (C : Finset Party) (F : Type*) where
  /-- Secret polynomial shares `f_j(point c)` for `c ∈ C`. -/
  secretShare : C → F
  /-- Blinding polynomial shares `f'_j(point c)` for `c ∈ C`. -/
  blindShare : C → F

/-- Complete adversary view for a qualified dealer set `Q` and static corrupt coalition `C` in
`Π_sdkg`: every dealer's Phase-1 and Phase-2 broadcasts together with every corrupt party's
received secret and blinding shares. -/
@[ext] structure SDKGView (params : Params F Party) (G : Type*) (Q C : Finset Party) where
  /-- Public two-phase broadcasts for all qualified dealers `j ∈ Q`. -/
  broadcast : Q → DealerBroadcast params G
  /-- Private secret and blinding shares sent by each `j ∈ Q` to `C`. -/
  corruptShares : Q → DealerCorruptShares C F

/-- Honest two-phase broadcast computed from `coins` for bases `g, h : G` using `Pedersen.commit`
and `Feldman.commit`. -/
@[expose] def DealerCoins.broadcast [AddCommMonoid G] [Module F G]
    (params : Params F Party) (g h : G) (coins : DealerCoins params) :
    DealerBroadcast params G where
  phase1 := Pedersen.commit params g h coins.secretTail coins.secret coins.blindTail coins.blind
  phase2 := Feldman.commit params g coins.secretTail coins.secret

/-- Honest corrupt-coalition shares computed from `coins`. -/
@[expose] noncomputable def DealerCoins.corruptShares (params : Params F Party) (C : Finset Party)
    (coins : DealerCoins params) : DealerCorruptShares C F where
  secretShare c := share params coins.secretTail coins.secret c.val
  blindShare c := share params coins.blindTail coins.blind c.val

section StaticSimulation

variable [AddCommGroup G] [Module F G] [DecidableEq Party]

private def mergeDealerCoins {params : Params F Party} (Q C : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params) :
    Q → DealerCoins params :=
  fun j =>
    if hjC : j.val ∈ C then
      corruptCoins ⟨j.val, Finset.mem_inter.mpr ⟨j.property, hjC⟩⟩
    else
      honestCoins ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hjC⟩⟩

private noncomputable def sdkgStaticOutcome (params : Params F Party) (g h : G)
    (Q C : Finset Party) (allCoins : Q → DealerCoins params) :
    JointOutcome Party G (Party → G) F (SDKGView params G Q C) C where
  view :=
    { broadcast := fun j => (allCoins j).broadcast params g h
      corruptShares := fun j => (allCoins j).corruptShares params C }
  honest i :=
    { pk := ∑ j : Q, ((allCoins j).broadcast params g h).phase2 0
      vk := fun p => ∑ j : Q,
        Feldman.evalCommit ((allCoins j).broadcast params g h).phase2 (params.point p)
      sk := ∑ j : Q, share params (allCoins j).secretTail (allCoins j).secret i.val }

omit [DecidableEq Party] in
private theorem sdkgStaticOutcome_honest_eq_dlKeyGenOf (params : Params F Party) (g h : G)
    (Q C : Finset Party) (allCoins : Q → DealerCoins params) :
    (sdkgStaticOutcome params g h Q C allCoins).honest =
      (dlKeyGenOf params g
        (∑ j : Q, (allCoins j).secret)
        (∑ j : Q, (allCoins j).secretTail)).honestOutputs C := by
  funext i
  simp only [sdkgStaticOutcome, dlKeyGenOf, KeyGenOutput.honestOutputs, DealerCoins.broadcast]
  congr 1
  · simp only [Feldman.commit_zero, sum_smul]
  · funext p
    simp only [Feldman.evalCommit_commit, ← sum_smul, ← share_sum]
  · exact (share_sum Finset.univ params (fun j : Q => (allCoins j).secretTail)
      (fun j : Q => (allCoins j).secret) i.val).symm

/-- Static-dealer `Π_sdkg` real execution for a fixed qualified dealer set `Q`: honest dealers in
`Q \ C` sample uniform `DealerCoins`, while the static adversary supplies fixed non-rushing
honest-format polynomials `corruptCoins` for `Q ∩ C`. -/
noncomputable def sdkgStaticRealExec [Fintype F] (params : Params F Party) (g h : G)
    (Q : Finset Party) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ Q ∩ C} → DealerCoins params)
      (fun C => SDKGView params G Q C) :=
  fun C corruptCoins =>
    (uniformOfFintype ({j : Party // j ∈ Q \ C} → DealerCoins params)).map fun honestCoins =>
      sdkgStaticOutcome params g h Q C (mergeDealerCoins Q C corruptCoins honestCoins)

/-- When the fixed qualified set is empty (`Q = ∅`), every outcome in the support of
`sdkgStaticRealExec params g h ∅ C corruptCoins` gives every honest party `pk = 0`. -/
theorem sdkgStaticRealExec_empty_honest_pk [Fintype F] (params : Params F Party) (g h : G)
    (C : Finset Party)
    (corruptCoins : {j : Party // j ∈ (∅ : Finset Party) ∩ C} → DealerCoins params)
    {outcome : JointOutcome Party G (Party → G) F (SDKGView params G ∅ C) C}
    (hout : outcome ∈ (sdkgStaticRealExec params g h ∅ C corruptCoins).support)
    (iStar : {i : Party // i ∉ C}) :
    (outcome.honest iStar).pk = 0 := by
  rw [sdkgStaticRealExec, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨honestCoins, -, rfl⟩
  simp [sdkgStaticOutcome]

private def otherDealerCoins {params : Params F Party} (Q C : Finset Party) (hStar : Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (j : {j : Party // j ∈ Q.erase hStar}) : DealerCoins params :=
  have hjQ : j.val ∈ Q := Finset.mem_of_mem_erase j.property
  have hjne : j.val ≠ hStar := (Finset.mem_erase.mp j.property).left
  if hjC : j.val ∈ C then
    corruptCoins ⟨j.val, Finset.mem_inter.mpr ⟨hjQ, hjC⟩⟩
  else
    restCoins ⟨j.val, Finset.mem_erase.mpr ⟨hjne, Finset.mem_sdiff.mpr ⟨hjQ, hjC⟩⟩⟩

private noncomputable def simSDKGView (params : Params F Party) (g h : G)
    (Q : Finset Party) {C : Finset Party} (hStar : Party) (L : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (target : CorruptKeyView Party G (Party → G) F C)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (blindStar : F × Randomness params) : SDKGView params G Q C :=
  let others := otherDealerCoins Q C hStar corruptCoins restCoins
  let pkStar : G := target.pk - ∑ j : Q.erase hStar, (others j).secret • g
  let vkStar : Party → G := fun p =>
    target.vk p - ∑ j : Q.erase hStar,
      share params (others j).secretTail (others j).secret p • g
  let phase2Star : Fin (params.threshold + 1) → G :=
    Feldman.interpCoeffCommit params L pkStar vkStar
  let bStar : DealerBroadcast params G :=
    { phase1 := phase2Star + Feldman.commit params h blindStar.snd blindStar.fst
      phase2 := phase2Star }
  let csStar : DealerCorruptShares C F :=
    { secretShare := fun c =>
        target.shares c - ∑ j : Q.erase hStar,
          share params (others j).secretTail (others j).secret c.val
      blindShare := fun c => share params blindStar.snd blindStar.fst c.val }
  { broadcast := fun j =>
      if hj : j.val = hStar then bStar
      else (others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩).broadcast params g h
    corruptShares := fun j =>
      if hj : j.val = hStar then csStar
      else (others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩).corruptShares params C }

/-- **Explicit `Π_sdkg` static-dealer simulator**: given ONLY
`target : CorruptKeyView Party G (Party → G) F C` (never the secret key, tail randomness, or
honest shares), samples coins for `(Q \ C).erase hStar` and a fresh Phase-1 blinding polynomial for
`hStar`, computes `hStar`'s residual `(pkStar, vkStar)` and corrupt secret shares by subtracting
the other dealers in `Q`, and programs `hStar`'s Phase-2 Feldman commitments via
`Feldman.interpCoeffCommit` over `L`. -/
noncomputable def sdkgStaticSimulator [Fintype F] (params : Params F Party) (g h : G)
    (Q : Finset Party) {C : Finset Party} (hStar : Party) (L : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params) :
    Simulator Party G (Party → G) F (SDKGView params G Q C) C :=
  fun target =>
    (uniformOfFintype ({j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)).bind
      fun restCoins =>
        (uniformOfFintype (F × Randomness params)).map fun blindStar =>
          simSDKGView params g h Q hStar L corruptCoins target restCoins blindStar

private def piFinsetInsertEquiv {α : Type*} (S : Finset Party) (a : Party) (ha : a ∈ S) :
    (S → α) ≃ α × (S.erase a → α) where
  toFun f := (f ⟨a, ha⟩, fun x => f ⟨x.val, Finset.mem_of_mem_erase x.property⟩)
  invFun p x :=
    if hx : x.val = a then p.fst
    else p.snd ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
  left_inv f := by
    funext x
    by_cases hx : x.val = a
    · simp only [hx, ↓reduceDIte]
      exact congrArg f (Subtype.ext hx.symm)
    · simp only [hx, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨v, rest⟩
    apply Prod.ext
    · simp only [↓reduceDIte]
    · funext x
      have hne : x.val ≠ a := (Finset.mem_erase.mp x.property).left
      simp only [hne, ↓reduceDIte]

private theorem mergeDealerCoins_at_hStar {params : Params F Party} (Q C : Finset Party)
    {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (starCoins : DealerCoins params) :
    mergeDealerCoins Q C corruptCoins
        ((piFinsetInsertEquiv (Q \ C) hStar
          (Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩)).symm (starCoins, restCoins))
        ⟨hStar, hhStarQ⟩ = starCoins := by
  simp only [mergeDealerCoins, hhStarC, ↓reduceDIte, piFinsetInsertEquiv, Equiv.coe_fn_symm_mk]

private theorem mergeDealerCoins_of_ne {params : Params F Party} (Q C : Finset Party)
    {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (starCoins : DealerCoins params)
    (j : Q) (hj : j.val ≠ hStar) :
    mergeDealerCoins Q C corruptCoins
        ((piFinsetInsertEquiv (Q \ C) hStar
          (Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩)).symm (starCoins, restCoins)) j =
      otherDealerCoins Q C hStar corruptCoins restCoins
        ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩ := by
  by_cases hjC : j.val ∈ C
  · simp only [mergeDealerCoins, otherDealerCoins, hjC, ↓reduceDIte]
  · simp only [mergeDealerCoins, otherDealerCoins, hjC, ↓reduceDIte, piFinsetInsertEquiv,
      Equiv.coe_fn_symm_mk, hj]

private theorem sum_coins_proj_eq {params : Params F Party} {M : Type*} [AddCommGroup M]
    (Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (allCoins : Q → DealerCoins params) (others : Q.erase hStar → DealerCoins params)
    (starCoins : DealerCoins params)
    (hat : allCoins ⟨hStar, hhStarQ⟩ = starCoins)
    (hne : ∀ (j : Q) (hj : j.val ≠ hStar),
      allCoins j = others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩)
    (proj : DealerCoins params → M) (tot : M)
    (hproj : proj starCoins = tot - ∑ j : Q.erase hStar, proj (others j)) :
    ∑ j : Q, proj (allCoins j) = tot := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨hStar, hhStarQ⟩), hat, hproj]
  have her : ∑ j ∈ Finset.univ.erase (⟨hStar, hhStarQ⟩ : Q), proj (allCoins j) =
      ∑ j : Q.erase hStar, proj (others j) :=
    Finset.sum_bij
      (fun j hj => ⟨j.val, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hj).left (Subtype.ext h), j.property⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun j _ => ⟨⟨j.val, Finset.mem_of_mem_erase j.property⟩,
        Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp j.property).left (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩)
      (fun j hj => congrArg proj (hne j fun h => (Finset.mem_erase.mp hj).left (Subtype.ext h)))
  rw [her, sub_add_cancel]

private def staticCoinsEquiv {params : Params F Party} (Q C : Finset Party)
    {hStar : Party} (hhStarHC : hStar ∈ Q \ C)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params) :
    ({j : Party // j ∈ Q \ C} → DealerCoins params) ≃
      (F × Randomness params) × ({j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params) ×
        (F × Randomness params) where
  toFun honestCoins :=
    let split := piFinsetInsertEquiv (Q \ C) hStar hhStarHC honestCoins
    let others := otherDealerCoins Q C hStar corruptCoins split.snd
    let sOff : F := ∑ j : Q.erase hStar, (others j).secret
    let rOff : Randomness params := ∑ j : Q.erase hStar, (others j).secretTail
    ((split.fst.secret + sOff, split.fst.secretTail + rOff), split.snd,
      (split.fst.blind, split.fst.blindTail))
  invFun := fun (total, restCoins, starBlind) =>
    let others := otherDealerCoins Q C hStar corruptCoins restCoins
    let sOff : F := ∑ j : Q.erase hStar, (others j).secret
    let rOff : Randomness params := ∑ j : Q.erase hStar, (others j).secretTail
    let starCoins : DealerCoins params :=
      ⟨total.fst - sOff, total.snd - rOff, starBlind.fst, starBlind.snd⟩
    (piFinsetInsertEquiv (Q \ C) hStar hhStarHC).symm (starCoins, restCoins)
  left_inv honestCoins := by
    dsimp only
    simp only [add_sub_cancel_right]
    exact Equiv.symm_apply_apply _ honestCoins
  right_inv := fun (total, restCoins, starBlind) => by
    rcases total with ⟨s, r⟩
    rcases starBlind with ⟨b, br⟩
    dsimp only
    simp only [Equiv.apply_symm_apply, sub_add_cancel]

private theorem sdkgStaticOutcome_shifted_eq (params : Params F Party) (g h : G)
    (Q C : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    {L : Finset Party} (hL : params.threshold ≤ L.card)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (total : F × Randomness params)
    (restCoins : {j : Party // j ∈ (Q \ C).erase hStar} → DealerCoins params)
    (starBlind : F × Randomness params) :
    sdkgStaticOutcome params g h Q C
      (mergeDealerCoins Q C corruptCoins
        ((staticCoinsEquiv Q C (Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩) corruptCoins).symm
          (total, restCoins, starBlind))) =
      { view := simSDKGView params g h Q hStar L corruptCoins
          ((dlKeyGenOf params g total.fst total.snd).corruptView C) restCoins starBlind
        honest := (dlKeyGenOf params g total.fst total.snd).honestOutputs C } := by
  let others := otherDealerCoins Q C hStar corruptCoins restCoins
  let sStar : F := total.fst - ∑ j : Q.erase hStar, (others j).secret
  let rStar : Randomness params := total.snd - ∑ j : Q.erase hStar, (others j).secretTail
  let starCoins : DealerCoins params := ⟨sStar, rStar, starBlind.fst, starBlind.snd⟩
  let allCoins : Q → DealerCoins params :=
    mergeDealerCoins Q C corruptCoins
      ((piFinsetInsertEquiv (Q \ C) hStar
        (Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩)).symm (starCoins, restCoins))
  change sdkgStaticOutcome params g h Q C allCoins = _
  have hat : allCoins ⟨hStar, hhStarQ⟩ = starCoins :=
    mergeDealerCoins_at_hStar Q C hhStarQ hhStarC corruptCoins restCoins starCoins
  have hne : ∀ (j : Q) (hj : j.val ≠ hStar),
      allCoins j = others ⟨j.val, Finset.mem_erase.mpr ⟨hj, j.property⟩⟩ :=
    fun j hj => mergeDealerCoins_of_ne Q C hhStarQ hhStarC corruptCoins restCoins starCoins j hj
  have hphase2 : Feldman.interpCoeffCommit params L
      (total.fst • g - ∑ j : Q.erase hStar, (others j).secret • g)
      (fun p => share params total.snd total.fst p • g -
        ∑ j : Q.erase hStar, share params (others j).secretTail (others j).secret p • g) =
      Feldman.commit params g rStar sStar := by
    funext k
    have hpk : total.fst • g - ∑ j : Q.erase hStar, (others j).secret • g = sStar • g := by
      rw [← sum_smul, ← sub_smul]
    have hvk : (fun p => share params total.snd total.fst p • g -
        ∑ j : Q.erase hStar, share params (others j).secretTail (others j).secret p • g) =
        fun p => share params rStar sStar p • g := by
      funext p; rw [← sum_smul, ← sub_smul, ← share_sum, ← share_sub]
    rw [hpk, hvk, Feldman.interpCoeffCommit_eq_coeff_smul params hL g sStar rStar k]
  refine JointOutcome.ext ?_ ?_
  · refine SDKGView.ext ?_ ?_
    · funext j
      by_cases hj : j.val = hStar
      · obtain rfl : j = ⟨hStar, hhStarQ⟩ := Subtype.ext hj
        simp only [sdkgStaticOutcome, simSDKGView, ↓reduceDIte, hat, DealerCoins.broadcast,
          Pedersen.commit, dlKeyGenOf, KeyGenOutput.corruptView]
        refine DealerBroadcast.ext ?_ hphase2.symm
        exact congrArg (· + Feldman.commit params h starBlind.snd starBlind.fst) hphase2.symm
      · simp only [sdkgStaticOutcome, simSDKGView, hj, ↓reduceDIte, hne j hj]
        rfl
    · funext j
      by_cases hj : j.val = hStar
      · obtain rfl : j = ⟨hStar, hhStarQ⟩ := Subtype.ext hj
        simp only [sdkgStaticOutcome, simSDKGView, ↓reduceDIte, hat, DealerCoins.corruptShares,
          dlKeyGenOf, KeyGenOutput.corruptView]
        refine DealerCorruptShares.ext ?_ rfl
        funext c
        dsimp only [starCoins, rStar, sStar]
        rw [← share_sum, ← share_sub]
      · simp only [sdkgStaticOutcome, simSDKGView, hj, ↓reduceDIte, hne j hj]
        rfl
  · rw [sdkgStaticOutcome_honest_eq_dlKeyGenOf,
      sum_coins_proj_eq Q hhStarQ allCoins others starCoins hat hne
        DealerCoins.secret total.fst rfl,
      sum_coins_proj_eq Q hhStarQ allCoins others starCoins hat hne
        DealerCoins.secretTail total.snd rfl]

/-- **Non-rushing, fixed-qualified-set, consistent-input intermediate step** toward
[BonehShoup2023], Theorem 22.12 (`Π_sdkg`, tracked in `#5684`; **not** full malicious `Π_sdkg`):
for a fixed qualified dealer set `Q` containing an honest dealer `hStar ∈ Q \ C`, a node set `L`
with `params.threshold ≤ L.card`, and non-rushing corrupt-coalition polynomials
`corruptCoins : {j // j ∈ Q ∩ C} → DealerCoins params` fixed independently of honest Phase-1
messages, `sdkgStaticRealExec` is identically equal to
`idealExecution (dlKeyGen params g) C (sdkgStaticSimulator ...)`. Because `Adv C` supplies
honest-format polynomials before observing honest broadcasts and cannot rush, equivocate, or abort,
this step holds unconditionally (even for `g = 0, h = 0`) without Pedersen hiding or
discrete-log binding. -/
theorem sdkgStaticRealExec_eq_idealExecution [Fintype F] (params : Params F Party) (g h : G)
    (Q C : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q) (hhStarC : hStar ∉ C)
    {L : Finset Party} (hL : params.threshold ≤ L.card)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params) :
    sdkgStaticRealExec params g h Q C corruptCoins =
      idealExecution (dlKeyGen params g) C
        (sdkgStaticSimulator params g h Q hStar L corruptCoins) := by
  let equiv := staticCoinsEquiv Q C (Finset.mem_sdiff.mpr ⟨hhStarQ, hhStarC⟩) corruptCoins
  rw [sdkgStaticRealExec]
  simp only [idealExecution, dlKeyGen, sdkgStaticSimulator, pmf_norm]
  relabel_uniform equiv.symm with p
  exact (sdkgStaticOutcome_shifted_eq params g h Q C hhStarQ hhStarC hL corruptCoins
    p.1 p.2.1 p.2.2).symm

/-- **Non-rushing, fixed-qualified-set, consistent-input intermediate step** toward
[BonehShoup2023], Theorem 22.12 (`Π_sdkg`, tracked in `#5684`; **not** full malicious `Π_sdkg`):
when `Q = Finset.univ` and `Adv C` supplies non-rushing honest-format polynomials
`{j // j ∈ Finset.univ ∩ C} → DealerCoins params` fixed before honest Phase-1 messages, every
coalition `C` with `C.card ≤ params.threshold` leaves at least one honest dealer (by
`params.threshold_lt_card`), so `sdkgStaticRealExec params g h Finset.univ` satisfies
`PerfectlySecure params.threshold (dlKeyGen params g)`. This holds unconditionally (even for
`g = 0, h = 0`) because rushing, equivocation, and adaptive selection of `Q` are excluded. -/
theorem sdkgStatic_perfectlySecure [Fintype F] (params : Params F Party) (g h : G) :
    PerfectlySecure params.threshold (dlKeyGen params g)
      (sdkgStaticRealExec params g h Finset.univ) := by
  intro C hC corruptCoins
  have hlt : C.card < (Finset.univ : Finset Party).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt hC params.threshold_lt_card
  obtain ⟨hStar, hhStarUniv, hhStarC⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨L, -, hLcard⟩ := Finset.exists_subset_card_eq (threshold_le_card_univ params)
  exact ⟨sdkgStaticSimulator params g h Finset.univ hStar L corruptCoins,
    (dkgAdvantage_eq_zero_iff (dlKeyGen params g) (sdkgStaticRealExec params g h Finset.univ)
      C corruptCoins (sdkgStaticSimulator params g h Finset.univ hStar L corruptCoins)).mpr
      (sdkgStaticRealExec_eq_idealExecution params g h Finset.univ C hhStarUniv hhStarC
        (le_of_eq hLcard.symm) corruptCoins)⟩

end StaticSimulation

/-! ### Malicious Static Dealers and Complaint-Based Disqualification -/

section Complaints

/-- Everything one dealer sends in `Π_sdkg`: its two-phase broadcast and, to every party `i`, a
secret share and a blinding share. A corrupt dealer may send arbitrary values. -/
@[ext] structure DealerMessages (params : Params F Party) (G : Type*) where
  /-- Public two-phase broadcast. -/
  broadcast : DealerBroadcast params G
  /-- Secret share sent to each party. -/
  secretShare : Party → F
  /-- Blinding share sent to each party. -/
  blindShare : Party → F

/-- Complete adversary view in the non-rushing, disqualify-on-complaint `Π_sdkg` step: the
broadcast of every dealer and the shares every dealer sends to the corrupt coalition `C`. Unlike
`SDKGView`, which indexes only a fixed qualified set `Q`, here `Q` depends on the adversary's
messages and the view covers every dealer in `Party`, including disqualified ones. -/
@[ext] structure SDKGNonRushingDisqualFullView (params : Params F Party) (G : Type*)
    (C : Finset Party) where
  /-- Public two-phase broadcast of every dealer. -/
  broadcast : Party → DealerBroadcast params G
  /-- Secret and blinding shares sent by every dealer to `C`. -/
  corruptShares : Party → DealerCorruptShares C F

/-- The shares that the coalition `C` receives in the messages `m`. -/
private def DealerMessages.corruptShares (params : Params F Party) (C : Finset Party)
    (m : DealerMessages params G) : DealerCorruptShares C F where
  secretShare c := m.secretShare c.val
  blindShare c := m.blindShare c.val

variable [AddCommGroup G] [Module F G]

/-- The messages of an honest dealer with coins `coins`. -/
@[expose] noncomputable def DealerCoins.messages (params : Params F Party) (g h : G)
    (coins : DealerCoins params) : DealerMessages params G where
  broadcast := coins.broadcast params g h
  secretShare := share params coins.secretTail coins.secret
  blindShare := share params coins.blindTail coins.blind

/-- Party `i` accepts the messages `m` of a dealer when its shares pass the Phase-1 Pedersen check
and the Phase-2 Feldman check; otherwise it complains about the dealer. -/
@[expose] def DealerMessages.Accepted (params : Params F Party) (g h : G)
    (m : DealerMessages params G) (i : Party) : Prop :=
  Pedersen.verifyShare params g h m.broadcast.phase1 i (m.secretShare i) (m.blindShare i) ∧
    Feldman.verifyShare params g m.broadcast.phase2 i (m.secretShare i)

/-- Every party accepts the messages of an honest dealer. -/
theorem DealerCoins.accepted_messages (params : Params F Party) (g h : G)
    (coins : DealerCoins params) (i : Party) :
    (coins.messages params g h).Accepted params g h i :=
  ⟨Pedersen.verifyShare_commit params g h _ _ _ _ i, Feldman.verifyShare_commit params g _ _ i⟩

/-- The qualified dealer set: the dealers about whom no honest party `i ∉ C` complains. -/
@[expose] noncomputable def qualified (params : Params F Party) (g h : G) (C : Finset Party)
    (msgs : Party → DealerMessages params G) : Finset Party :=
  open scoped Classical in
  Finset.univ.filter fun j => ∀ i ∉ C, (msgs j).Accepted params g h i

variable [DecidableEq Party]

/-- The messages of all dealers when the corrupt dealers send `corruptMsgs` and the honest
dealers follow the protocol with `honestCoins`. -/
private noncomputable def allMessages (params : Params F Party) (g h : G) (C : Finset Party)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    (honestCoins : {j : Party // j ∉ C} → DealerCoins params) :
    Party → DealerMessages params G :=
  fun j => if hj : j ∈ C then corruptMsgs ⟨j, hj⟩ else (honestCoins ⟨j, hj⟩).messages params g h

/-- The joint outcome of the non-rushing, disqualify-on-complaint `Π_sdkg` step for the messages
`msgs` of all dealers: the adversary sees all broadcasts and its shares, and every honest party sums
the contributions of the qualified dealers. -/
private noncomputable def sdkgNonRushingDisqualOutcome (params : Params F Party) (g h : G)
    (C : Finset Party) (msgs : Party → DealerMessages params G) :
    JointOutcome Party G (Party → G) F (SDKGNonRushingDisqualFullView params G C) C where
  view :=
    { broadcast := fun j => (msgs j).broadcast
      corruptShares := fun j => (msgs j).corruptShares params C }
  honest i :=
    { pk := ∑ j ∈ qualified params g h C msgs, (msgs j).broadcast.phase2 0
      vk := fun p => ∑ j ∈ qualified params g h C msgs,
        Feldman.evalCommit (msgs j).broadcast.phase2 (params.point p)
      sk := ∑ j ∈ qualified params g h C msgs, (msgs j).secretShare i.val }

/-- Non-rushing, disqualify-on-complaint `Π_sdkg` real execution with malicious dealers. The corrupt
dealers send arbitrary messages `corruptMsgs`, fixed before the honest dealers' messages
(non-rushing). The honest dealers in `Finset.univ \ C` sample uniform `DealerCoins`. A dealer is
disqualified as soon as one honest party complains about it (`qualified`). -/
noncomputable def sdkgNonRushingDisqualRealExec [Fintype F] (params : Params F Party) (g h : G) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ C} → DealerMessages params G)
      (fun C => SDKGNonRushingDisqualFullView params G C) :=
  fun C corruptMsgs =>
    (uniformOfFintype ({j : Party // j ∉ C} → DealerCoins params)).map fun honestCoins =>
      sdkgNonRushingDisqualOutcome params g h C
        (allMessages params g h C corruptMsgs honestCoins)

/-- Every outcome in the support of `sdkgNonRushingDisqualRealExec params g h C corruptMsgs`
arises from honest dealer coins `honestCoins` and assigns each honest party `i` the sum of
secret shares over the qualified dealers `qualified params g h C msgs`. -/
theorem mem_support_sdkgNonRushingDisqualRealExec [Fintype F] (params : Params F Party)
    (g h : G) (C : Finset Party)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    {outcome : JointOutcome Party G (Party → G) F (SDKGNonRushingDisqualFullView params G C) C}
    (hout : outcome ∈ (sdkgNonRushingDisqualRealExec params g h C corruptMsgs).support) :
    ∃ honestCoins : {j : Party // j ∉ C} → DealerCoins params,
      let msgs : Party → DealerMessages params G := fun j =>
        if hj : j ∈ C then corruptMsgs ⟨j, hj⟩
        else (honestCoins ⟨j, hj⟩).messages params g h
      ∀ i : {i : Party // i ∉ C},
        (outcome.honest i).sk = ∑ j ∈ qualified params g h C msgs, (msgs j).secretShare i.val := by
  rw [sdkgNonRushingDisqualRealExec, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨honestCoins, -, rfl⟩
  exact ⟨honestCoins, fun _ => rfl⟩

/-- The qualified set as a function of the corrupt dealers' messages alone. -/
private noncomputable def qualOf (params : Params F Party) (g h : G) (C : Finset Party)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G) : Finset Party :=
  open scoped Classical in
  Finset.univ.filter fun j =>
    ∀ hj : j ∈ C, ∀ i ∉ C, (corruptMsgs ⟨j, hj⟩).Accepted params g h i

private theorem mem_qualOf {params : Params F Party} {g h : G} {C : Finset Party}
    {corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G} {j : Party} :
    j ∈ qualOf params g h C corruptMsgs ↔
      ∀ hj : j ∈ C, ∀ i ∉ C, (corruptMsgs ⟨j, hj⟩).Accepted params g h i := by
  simp only [qualOf, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_qualOf_of_notMem {params : Params F Party} {g h : G} {C : Finset Party}
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G) (j : Party) (hj : j ∉ C) :
    j ∈ qualOf params g h C corruptMsgs :=
  mem_qualOf.mpr fun hjC => absurd hjC hj

private theorem qualified_allMessages (params : Params F Party) (g h : G) (C : Finset Party)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    (honestCoins : {j : Party // j ∉ C} → DealerCoins params) :
    qualified params g h C (allMessages params g h C corruptMsgs honestCoins) =
      qualOf params g h C corruptMsgs := by
  ext j
  rw [mem_qualOf]
  simp only [qualified, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hacc hj i hi => ?_, fun hacc i hi => ?_⟩
  · simpa only [allMessages, hj, ↓reduceDIte] using hacc i hi
  · by_cases hj : j ∈ C
    · simpa only [allMessages, hj, ↓reduceDIte] using hacc hj i hi
    · simpa only [allMessages, hj, ↓reduceDIte] using
        DealerCoins.accepted_messages params g h (honestCoins ⟨j, hj⟩) i

/-- Coins explaining the messages `m` of a dealer to the honest parties `i ∉ C`: a secret
polynomial whose Feldman commitment is the Phase-2 broadcast and whose shares are the secret
shares sent to the honest parties (arbitrary if no such polynomial exists). -/
private noncomputable def extractCoins (params : Params F Party) (g : G) (C : Finset Party)
    (m : DealerMessages params G) : DealerCoins params :=
  open scoped Classical in
  if hc : ∃ c : F × Randomness params, Feldman.commit params g c.snd c.fst = m.broadcast.phase2 ∧
      ∀ i ∉ C, share params c.snd c.fst i = m.secretShare i then
    ⟨hc.choose.fst, hc.choose.snd, 0, 0⟩
  else
    ⟨0, 0, 0, 0⟩

private theorem extractCoins_spec (params : Params F Party) {g : G} (hg : g ≠ 0) (h : G)
    {C : Finset Party} (hC : authorized params (Finset.univ \ C)) (m : DealerMessages params G)
    (hacc : ∀ i ∉ C, m.Accepted params g h i) :
    Feldman.commit params g (extractCoins params g C m).secretTail
        (extractCoins params g C m).secret = m.broadcast.phase2 ∧
      ∀ i ∉ C, share params (extractCoins params g C m).secretTail
        (extractCoins params g C m).secret i = m.secretShare i := by
  have hex : ∃ c : F × Randomness params,
      Feldman.commit params g c.snd c.fst = m.broadcast.phase2 ∧
        ∀ i ∉ C, share params c.snd c.fst i = m.secretShare i := by
    obtain ⟨c, hcA, hcσ⟩ :=
      Feldman.exists_coins_of_verified params hg m.broadcast.phase2 hC m.secretShare
        fun i hi => (hacc i (Finset.mem_sdiff.mp hi).right).right
    exact ⟨c, hcA, fun i hi => hcσ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  rw [extractCoins, dite_eq_left hex]
  exact hex.choose_spec

/-- The coins of the qualified corrupt dealers, extracted from their messages. -/
private noncomputable def corruptCoinsOf (params : Params F Party) (g h : G) (C : Finset Party)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G) :
    {j : Party // j ∈ qualOf params g h C corruptMsgs ∩ C} → DealerCoins params :=
  fun j => extractCoins params g C (corruptMsgs ⟨j.val, (Finset.mem_inter.mp j.property).right⟩)

/-- Replace the parts of a static view that belong to corrupt dealers by the corrupt dealers' own
messages. -/
private def patchView {params : Params F Party} (Q C : Finset Party)
    (hQ : ∀ j, j ∉ C → j ∈ Q) (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    (v : SDKGView params G Q C) : SDKGNonRushingDisqualFullView params G C where
  broadcast j :=
    if hj : j ∈ C then (corruptMsgs ⟨j, hj⟩).broadcast else v.broadcast ⟨j, hQ j hj⟩
  corruptShares j :=
    if hj : j ∈ C then (corruptMsgs ⟨j, hj⟩).corruptShares params C
    else v.corruptShares ⟨j, hQ j hj⟩

/-- **Simulator for the non-rushing, disqualify-on-complaint `Π_sdkg` step**: from
`target : CorruptKeyView` alone, compute the qualified set and the coins of the qualified corrupt
dealers from the corrupt dealers' messages, run `sdkgStaticSimulator` for them, and put the
corrupt dealers' own messages into the view. -/
noncomputable def sdkgNonRushingDisqualSimulator [Fintype F] (params : Params F Party) (g h : G)
    {C : Finset Party} (hStar : Party)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G) :
    Simulator Party G (Party → G) F (SDKGNonRushingDisqualFullView params G C) C :=
  fun target =>
    (sdkgStaticSimulator params g h (qualOf params g h C corruptMsgs) hStar Finset.univ
      (corruptCoinsOf params g h C corruptMsgs) target).map
      (patchView _ C (mem_qualOf_of_notMem corruptMsgs) corruptMsgs)

private theorem sdkgNonRushingDisqualOutcome_allMessages_eq (params : Params F Party) (g h : G)
    {C Q : Finset Party} (hQ : ∀ j, j ∉ C → j ∈ Q)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params)
    (hqual : qualified params g h C (allMessages params g h C corruptMsgs fun j =>
      honestCoins ⟨j.val, Finset.mem_sdiff.mpr ⟨hQ j.val j.property, j.property⟩⟩) = Q)
    (hcoins : ∀ j (hj : j ∈ Q ∩ C),
      Feldman.commit params g (corruptCoins ⟨j, hj⟩).secretTail (corruptCoins ⟨j, hj⟩).secret =
          (corruptMsgs ⟨j, (Finset.mem_inter.mp hj).right⟩).broadcast.phase2 ∧
        ∀ i ∉ C, share params (corruptCoins ⟨j, hj⟩).secretTail (corruptCoins ⟨j, hj⟩).secret i =
          (corruptMsgs ⟨j, (Finset.mem_inter.mp hj).right⟩).secretShare i) :
    sdkgNonRushingDisqualOutcome params g h C (allMessages params g h C corruptMsgs fun j =>
        honestCoins ⟨j.val, Finset.mem_sdiff.mpr ⟨hQ j.val j.property, j.property⟩⟩) =
      ⟨patchView Q C hQ corruptMsgs
          (sdkgStaticOutcome params g h Q C (mergeDealerCoins Q C corruptCoins honestCoins)).view,
        (sdkgStaticOutcome params g h Q C
          (mergeDealerCoins Q C corruptCoins honestCoins)).honest⟩ := by
  set msgs := allMessages params g h C corruptMsgs fun j =>
    honestCoins ⟨j.val, Finset.mem_sdiff.mpr ⟨hQ j.val j.property, j.property⟩⟩
  have hagree : ∀ j : Q,
      Feldman.commit params g (mergeDealerCoins Q C corruptCoins honestCoins j).secretTail
          (mergeDealerCoins Q C corruptCoins honestCoins j).secret =
        (msgs j.val).broadcast.phase2 ∧
      ∀ i ∉ C, share params (mergeDealerCoins Q C corruptCoins honestCoins j).secretTail
          (mergeDealerCoins Q C corruptCoins honestCoins j).secret i =
        (msgs j.val).secretShare i := by
    intro j
    by_cases hjC : j.val ∈ C
    · simp only [msgs, mergeDealerCoins, allMessages, hjC, ↓reduceDIte]
      exact hcoins j.val (Finset.mem_inter.mpr ⟨j.property, hjC⟩)
    · simp only [msgs, mergeDealerCoins, allMessages, hjC, ↓reduceDIte]
      exact ⟨rfl, fun _ _ => rfl⟩
  refine JointOutcome.ext ?_ ?_
  · refine SDKGNonRushingDisqualFullView.ext ?_ ?_ <;> funext j <;> by_cases hj : j ∈ C <;>
      simp only [sdkgNonRushingDisqualOutcome, sdkgStaticOutcome, patchView, msgs, allMessages,
        mergeDealerCoins, DealerCoins.messages, DealerMessages.corruptShares,
        DealerCoins.corruptShares, hj, ↓reduceDIte]
  · funext i
    simp only [sdkgNonRushingDisqualOutcome, sdkgStaticOutcome, hqual]
    congr 1
    · rw [← Finset.sum_coe_sort Q]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [DealerCoins.broadcast, (hagree j).left]
    · funext p
      rw [← Finset.sum_coe_sort Q]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [DealerCoins.broadcast, (hagree j).left]
    · rw [← Finset.sum_coe_sort Q]
      exact Finset.sum_congr rfl fun j _ => ((hagree j).right i.val i.property).symm

/-- **Malicious non-rushing static dealers with complaint-based disqualification**, an
intermediate step toward [BonehShoup2023], Theorem 22.12 (`Π_sdkg`, tracked in `#5684`; **not**
full `Π_sdkg`). Let `g ≠ 0`, let the honest parties `Finset.univ \ C` form an authorized set, and
let `hStar ∉ C`. The corrupt dealers may send arbitrary broadcasts and shares `corruptMsgs`, fixed
before the honest dealers' messages. Every dealer that some honest party complains about is
disqualified. Then `sdkgNonRushingDisqualRealExec` is identically equal to
`idealExecution (dlKeyGen params g) C (sdkgNonRushingDisqualSimulator ...)`. No hardness assumption
is needed: a dealer that every honest party accepts is bound to one polynomial by the Feldman
checks, because `g ≠ 0` and the honest parties are authorized. -/
theorem sdkgNonRushingDisqualRealExec_eq_idealExecution [Fintype F] (params : Params F Party)
    {g : G} (hg : g ≠ 0) (h : G) (C : Finset Party) (hC : authorized params (Finset.univ \ C))
    {hStar : Party} (hhStarC : hStar ∉ C)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G) :
    sdkgNonRushingDisqualRealExec params g h C corruptMsgs =
      idealExecution (dlKeyGen params g) C
        (sdkgNonRushingDisqualSimulator params g h hStar corruptMsgs) := by
  have hmem : ∀ j, j ∈ qualOf params g h C corruptMsgs \ C ↔ j ∉ C := fun j =>
    ⟨fun hj => (Finset.mem_sdiff.mp hj).right,
      fun hj => Finset.mem_sdiff.mpr ⟨mem_qualOf_of_notMem corruptMsgs j hj, hj⟩⟩
  let e : ({j : Party // j ∈ qualOf params g h C corruptMsgs \ C} → DealerCoins params) ≃
      ({j : Party // j ∉ C} → DealerCoins params) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight hmem) (Equiv.refl _)
  have hstatic := sdkgStaticRealExec_eq_idealExecution params g h
    (qualOf params g h C corruptMsgs) C
    (mem_qualOf_of_notMem corruptMsgs hStar hhStarC) hhStarC (threshold_le_card_univ params)
    (corruptCoinsOf params g h C corruptMsgs)
  unfold sdkgNonRushingDisqualSimulator
  rw [idealExecution_map_view, ← hstatic]
  unfold sdkgNonRushingDisqualRealExec sdkgStaticRealExec
  relabel_uniform e with honestCoins
  exact (sdkgNonRushingDisqualOutcome_allMessages_eq params g h (mem_qualOf_of_notMem corruptMsgs)
    corruptMsgs (corruptCoinsOf params g h C corruptMsgs) honestCoins
    (qualified_allMessages params g h C corruptMsgs _)
    fun j hj => extractCoins_spec params hg h hC _
      (mem_qualOf.mp (Finset.mem_inter.mp hj).left (Finset.mem_inter.mp hj).right)).symm

/-- **Malicious non-rushing static dealers with complaint-based disqualification**, an
intermediate step toward [BonehShoup2023], Theorem 22.12 (`Π_sdkg`, tracked in `#5684`; **not**
full `Π_sdkg`): for `g ≠ 0` and an honest majority `2 * params.threshold < Fintype.card Party`,
`sdkgNonRushingDisqualRealExec params g h` satisfies
`PerfectlySecure params.threshold (dlKeyGen params g)`. -/
theorem sdkgNonRushingDisqual_perfectlySecure [Fintype F] (params : Params F Party) {g : G}
    (hg : g ≠ 0) (h : G) (hn : 2 * params.threshold < Fintype.card Party) :
    PerfectlySecure params.threshold (dlKeyGen params g)
      (sdkgNonRushingDisqualRealExec params g h) := by
  intro C hC corruptMsgs
  have hcard : (Finset.univ \ C).card = Fintype.card Party - C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
  have hauth : authorized params (Finset.univ \ C) := by
    rw [authorized, hcard]
    omega
  obtain ⟨hStar, hhStar⟩ : (Finset.univ \ C).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) hauth)
  exact ⟨sdkgNonRushingDisqualSimulator params g h hStar corruptMsgs,
    (dkgAdvantage_eq_zero_iff (dlKeyGen params g) (sdkgNonRushingDisqualRealExec params g h) C
      corruptMsgs (sdkgNonRushingDisqualSimulator params g h hStar corruptMsgs)).mpr
      (sdkgNonRushingDisqualRealExec_eq_idealExecution params hg h C hauth
        (Finset.mem_sdiff.mp hhStar).right corruptMsgs)⟩

end Complaints

end SDKG

end Cslib.Crypto.Protocols.Threshold.DKG
