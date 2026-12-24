/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Probability.UniversalHash.DeterministicLeakage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Lossy and tight security reductions

This module formalizes three `ProbComp`-native game-level cryptographic reduction frameworks that
avoid or make explicit security-loss factors across hybrid steps. Planned concrete library
consumers—Peikert–Waters DDH/LWE LTDF instantiations, concrete lossy identification schemes, and
selective-to-adaptive security upgrades for `BonehBoyenIBE`, `BBGHIBE`, and
`DodisYampolskiyVRF`—are tracked in issue #18292.

1. **Lossy trapdoor functions and canonical PKE / commitment constructions**
   (`LossyTrapdoorFunction`, after [PeikertWaters2008]; locator not verified against primary PDF):
   a function family with a `ProbComp` injective key branch admitting exact trapdoor inversion and
   a `ProbComp` lossy key branch whose image cardinality is bounded by `lossyImageBound`. Combining
   a lossy key with any two-universal hash family ([CarterWegman1979]) yields conditional
   leftover-hash extraction (`LossyTrapdoorFunction.closeTo_lossy_eval_hash` for arbitrary
   codomain `Y` and seed type `Seed`, and `LossyTrapdoorFunction.dist_lossy_eval_hash_le` in the
   finite `dist` metric) via `CslibFrontier.Probability.UniversalHash.DeterministicLeakage`. From
   any `LossyTrapdoorFunction`, we instantiate:
   * **IND-CPA public-key encryption** (`ltdfPKE : Cslib.Crypto.PKE`, parameterized by an explicit
     domain sampler `sampleX : ProbComp X`): perfect decryption correctness (`ltdfPKE_correct :
     (ltdfPKE F seed hash sampleX).Correct`) and a tight `PKE.cpaExperiment` reduction
     (`ltdfIndCpaReduction`, certified `IsPPTOn` via `isPPTOn_ltdfIndCpaReduction` for any
     fair-coin-realizable `sampleX`; exact `$ᵗ X` is realizable only when `|X|` is a power of two)
     to injective-vs-lossy key indistinguishability with factor `2`, sampler slack `2 · δ`, and
     additive extraction error `√(|M| · L / |X|)` (`ltdfPKE_cpaExperiment_advantage_le`), using
     `Game.advantage_le_two_mul_uniform_bool_xor`.
   * **Statistically hiding, computationally binding commitments**
     (`ltdfCommitment : Cslib.Crypto.Commitment.Scheme`, parameterized by `sampleX : ProbComp X`):
     perfect correctness (`ltdfCommitment_correct`), unconditional **adaptive** statistical hiding
     `≤ 2 · δ + √(|M| · L / |X|)` in `Commitment.Scheme.hidingExperiment` against arbitrary
     (unbounded) two-stage receivers (`ltdfCommitment_hidingExperiment_advantage_le`), and an exact
     1-to-1 binding reduction (`ltdfBindingReduction`, certified `IsPPTOn` via
     `isPPTOn_ltdfBindingReduction`) in `Commitment.Scheme.bindingExperiment`
     (`ltdfCommitment_bindingExperiment_succProbability_eq`).
2. **Lossy identification** (`LossyIdentification`, after
   [AbdallaFouqueLyubashevskyTibouchi2012]; locator not verified against primary PDF): a 3-move
   identification scheme wrapping a canonical `Protocols.SigmaProtocol` with `ProbComp` real and
   lossy key generation, honest completeness on supported real keys (`complete`), exact equivalence
   between `impersonationExperiment` and `SigmaProtocol.directAttack`
   (`eval_impersonationExperiment_eq_directAttack`), and tight direct-impersonation soundness
   without rewinding loss (`succProbability_impersonationExperiment_le`, with additive slack
   `2 · δ` when `sampleCh` is `δ`-close to uniform) via the explicit sampler-parameterized
   `ProbComp` reduction `impersonationReduction` (certified `IsPPTOn` via
   `isPPTOn_impersonationReduction` for any fair-coin-realizable `sampleCh`; exact `$ᵗ Ch` is
   realizable only when `|Ch|` is a power of two).
3. **Adaptive-to-selective complexity leveraging** (`AdaptiveOutcome`, `AdaptiveToSelective`):
   exact `|Tag|`-scaling identities for adaptive search/winning experiments
   (`succProbability_adaptiveExperiment_eq`), distinguishing experiments with false-on-abort
   (`advantage_adaptiveExperiment_guess_eq`) and fresh-coin-on-abort
   (`advantage_adaptiveExperiment_coin_eq`), and guessing bias
   (`guessingAdvantage_adaptiveExperiment_eq`).

All security bounds in this module are concrete single-instance steps at fixed parameters paired
with modular `IsPPTOn` efficiency certificates for the explicit reductions; asymptotic security
theorems for concrete DDH/LWE, lossy identification, and IBE/VRF instantiations are tracked in
#18292. Because fair-coin clocked Turing machines assign dyadic output probabilities `m / 2 ^ τ`,
exact uniform sampling `$ᵗ X` or `$ᵗ Ch` is fair-coin `IsPPTOn`-realizable only when `|X|` or
`|Ch|` is a power of two (see `manual/programs-crypto-and-probability/programs-and-realization.md`).
Parameterizing `ltdfPKE`, `ltdfIndCpaReduction`, `ltdfCommitment`, and
`LossyIdentification.impersonationReduction` over explicit samplers `sampleX` and `sampleCh` with
`CloseTo` slack `δ` supports both exact power-of-two samplers (`δ = 0`) and approximate modular
samplers such as `ProbComp.sampleModNat` on odd-modulus spaces `ZMod q`.

## Main definitions

* `Cslib.Crypto.LossyTrapdoorFunction`: injective/lossy trapdoor function family with `ProbComp`
  key generation.
* `Cslib.Crypto.LossyTrapdoorFunction.keyIndExperimentInj`,
  `Cslib.Crypto.LossyTrapdoorFunction.keyIndExperimentLossy`: injective-vs-lossy key
  indistinguishability experiments.
* `Cslib.Crypto.LtdfPublicKey`, `Cslib.Crypto.LtdfSecretKey`, `Cslib.Crypto.LtdfCiphertext`,
  `Cslib.Crypto.encLtdfPublicKey`, `Cslib.Crypto.encLtdfCiphertext`,
  `Cslib.Crypto.encBindingCollision`: named record types and structure encodings for LTDF PKE and
  commitment constructions.
* `Cslib.Crypto.ltdfPKE`, `Cslib.Crypto.ltdfIndCpaReduction`: LTDF-based `Cslib.Crypto.PKE` scheme
  and its explicit tight IND-CPA key-distinguishing reduction.
* `Cslib.Crypto.ltdfCommitment`, `Cslib.Crypto.ltdfBindingReduction`: LTDF-based
  `Cslib.Crypto.Commitment.Scheme` and its explicit 1-to-1 binding reduction.
* `Cslib.Crypto.LossyIdentification`, `Cslib.Crypto.LossyIdentification.ofCardBound`,
  `Cslib.Crypto.LossyIdentification.impersonationExperiment`,
  `Cslib.Crypto.LossyIdentification.keyIndExperimentReal`,
  `Cslib.Crypto.LossyIdentification.keyIndExperimentLossy`,
  `Cslib.Crypto.LossyIdentification.impersonationReduction`: lossy 3-move identification scheme
  built on `Protocols.SigmaProtocol` and its tight impersonation reduction.
* `Cslib.Crypto.AdaptiveOutcome`, `Cslib.Crypto.AdaptiveToSelective`,
  `Cslib.Crypto.AdaptiveToSelective.ofAdaptive`,
  `Cslib.Crypto.AdaptiveToSelective.adaptiveExperiment`,
  `Cslib.Crypto.AdaptiveToSelective.selectiveGuessExperiment`,
  `Cslib.Crypto.AdaptiveToSelective.selectiveCoinExperiment`: adaptive-to-selective target-guessing
  reductions.

## Main results

* `Cslib.Crypto.LossyTrapdoorFunction.eval_injective_of_mem_sampleInj`,
  `Cslib.Crypto.LossyTrapdoorFunction.closeTo_lossy_eval_hash`,
  `Cslib.Crypto.LossyTrapdoorFunction.dist_lossy_eval_hash_le`: injectivity on real keys and
  conditional leftover-hash extraction on lossy keys (in `CloseTo` form without finiteness on `Y`
  or `Seed`, and in finite `dist` form).
* `Cslib.Crypto.ltdfPKE_correct`, `Cslib.Crypto.ltdfPKE_cpaExperiment_advantage_le`,
  `Cslib.Crypto.isPPTOn_ltdfIndCpaReduction`: correctness, tight IND-CPA bound, and `IsPPTOn`
  efficiency certificate for `ltdfPKE`.
* `Cslib.Crypto.ltdfCommitment_correct`,
  `Cslib.Crypto.ltdfCommitment_hidingExperiment_advantage_le`,
  `Cslib.Crypto.ltdfCommitment_bindingExperiment_succProbability_eq`,
  `Cslib.Crypto.isPPTOn_ltdfBindingReduction`: correctness, unconditional adaptive statistical
  hiding, exact 1-to-1 computational binding, and `IsPPTOn` efficiency certificate for
  `ltdfCommitment`.
* `Cslib.Crypto.LossyIdentification.eval_impersonationExperiment_eq_directAttack`,
  `Cslib.Crypto.LossyIdentification.succProbability_impersonationExperiment_le`,
  `Cslib.Crypto.LossyIdentification.isPPTOn_impersonationReduction`: `SigmaProtocol.directAttack`
  bridge, tight impersonation soundness without rewinding loss, and `IsPPTOn` efficiency
  certificate for `LossyIdentification`.
* `Cslib.Crypto.AdaptiveToSelective.succProbability_adaptiveExperiment_eq`,
  `Cslib.Crypto.AdaptiveToSelective.advantage_adaptiveExperiment_guess_eq`,
  `Cslib.Crypto.AdaptiveToSelective.advantage_adaptiveExperiment_coin_eq`,
  `Cslib.Crypto.AdaptiveToSelective.guessingAdvantage_adaptiveExperiment_eq`: exact
  complexity-leveraging identities.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.10.4 (Theorem 8.11), Section 8.12 (Definition 8.8),
  Section 11.2 (Definition 11.1 and Attack Game 11.1), Section 18.2 (Definition 18.1),
  Section 18.3 (Attack Game 18.1, p. 720), and Section 19.6.
* [J. L. Carter, M. N. Wegman, *Universal Classes of Hash Functions*][CarterWegman1979].
* [C. Peikert, B. Waters, *Lossy Trapdoor Functions and Their Applications*][PeikertWaters2008]
  (locator not verified against primary PDF).
* [M. Abdalla, P.-A. Fouque, V. Lyubashevsky, M. Tibouchi, *Tightly-Secure Signatures from Lossy
  Identification Schemes*][AbdallaFouqueLyubashevskyTibouchi2012] (locator not verified against
  primary PDF).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators NNReal Cslib.Probability.PMF

/-! ### Lossy trapdoor functions and conditional leftover-hash extraction -/

/-- A lossy trapdoor function family (after [PeikertWaters2008]; locator not verified against
primary PDF) with public keys `PK`, secret keys `SK`, finite domain `X`, and codomain `Y`.
Injective keys sampled by `sampleInj` admit exact trapdoor inversion via `invert`, while lossy
keys sampled by `sampleLossy` collapse `X` into an image of cardinality at most
`lossyImageBound`. Concrete DDH/LWE instantiations are tracked in #18292. -/
structure LossyTrapdoorFunction (PK SK X Y : Type) [Fintype X] [DecidableEq Y] where
  /-- Key-generation program for the injective (real) branch. -/
  sampleInj : ProbComp (PK × SK)
  /-- Key-generation program for the lossy (simulated) branch. -/
  sampleLossy : ProbComp PK
  /-- Deterministic public evaluation function. -/
  eval : PK → X → Y
  /-- Deterministic trapdoor inversion algorithm for the injective branch. -/
  invert : SK → Y → X
  /-- Upper bound on the image cardinality of every lossy evaluation map. -/
  lossyImageBound : ℕ
  /-- Every key pair in the support of `sampleInj` inverts `eval` everywhere on `X`. -/
  invert_eval : ∀ keys ∈ (ProbComp.eval sampleInj).support, ∀ x : X,
    invert keys.2 (eval keys.1 x) = x
  /-- Every key in the support of `sampleLossy` has image cardinality at most `lossyImageBound`. -/
  card_image_lossy : ∀ pk ∈ (ProbComp.eval sampleLossy).support,
    (Finset.univ.image (eval pk)).card ≤ lossyImageBound

namespace LossyTrapdoorFunction

variable {PK SK X Y : Type} [Fintype X] [DecidableEq Y]

/-- Every key pair in the support of `sampleInj` induces an injective evaluation map. -/
theorem eval_injective_of_mem_sampleInj (F : LossyTrapdoorFunction PK SK X Y)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval F.sampleInj).support) :
    Function.Injective (F.eval keys.1) :=
  Function.LeftInverse.injective (F.invert_eval keys hkeys)

/-- Injective-key distinguishing experiment: sample `(pk, sk) ← F.sampleInj` and run `D pk`. -/
@[expose] def keyIndExperimentInj (F : LossyTrapdoorFunction PK SK X Y)
    (D : PK → Experiment) : Experiment := do
  let keys ← F.sampleInj
  D keys.1

/-- Lossy-key distinguishing experiment: sample `pk ← F.sampleLossy` and run `D pk`. -/
@[expose] def keyIndExperimentLossy (F : LossyTrapdoorFunction PK SK X Y)
    (D : PK → Experiment) : Experiment := do
  let pk ← F.sampleLossy
  D pk

/-- **Leftover-hash extraction on the lossy branch of a `LossyTrapdoorFunction` (`CloseTo`
form).** For every lossy key `pk` in the support of `F.sampleLossy`, revealing `F.eval pk x` and
the seed `s` leaves `hash s x` within statistical distance
`√(|Output| · F.lossyImageBound / |X|) / 2` of uniform over arbitrary (possibly infinite) codomain
`Y` and seed type `Seed` ([BonehShoup2023], Section 8.10.4, Theorem 8.11; [PeikertWaters2008],
locator not verified against primary PDF). -/
theorem closeTo_lossy_eval_hash [Nonempty X]
    {Seed Output : Type} [Fintype Output] [Nonempty Output]
    (F : LossyTrapdoorFunction PK SK X Y)
    {pk : PK} (hpk : pk ∈ (ProbComp.eval F.sampleLossy).support)
    {seed : ProbComp Seed} {hash : Seed → X → Output}
    (hhash : IsTwoUniversal (ProbComp.eval seed) hash) :
    CloseTo (uniformMapSeededHash (F.eval pk) (ProbComp.eval seed) hash)
      (uniformMapSeededUniform (F.eval pk) (ProbComp.eval seed))
      (ENNReal.ofReal
        (Real.sqrt ((Fintype.card Output : ℝ) * F.lossyImageBound / Fintype.card X) / 2)) :=
  hhash.closeTo_leftover_hash_of_card_image_le (ProbComp.eval_support_finite seed)
    (F.card_image_lossy pk hpk)

/-- **Leftover-hash extraction on the lossy branch of a `LossyTrapdoorFunction` (finite `dist`
form).** For every lossy key `pk` in the support of `F.sampleLossy`, revealing `F.eval pk x` and
the seed `s` leaves `hash s x` within statistical distance
`√(|Output| · F.lossyImageBound / |X|) / 2` of uniform ([BonehShoup2023], Section 8.10.4,
Theorem 8.11; [PeikertWaters2008], locator not verified against primary PDF). -/
theorem dist_lossy_eval_hash_le [Nonempty X] [Fintype Y]
    {Seed Output : Type} [Fintype Seed] [Fintype Output] [Nonempty Output]
    (F : LossyTrapdoorFunction PK SK X Y)
    {pk : PK} (hpk : pk ∈ (ProbComp.eval F.sampleLossy).support)
    {seed : ProbComp Seed} {hash : Seed → X → Output}
    (hhash : IsTwoUniversal (ProbComp.eval seed) hash) :
    dist (uniformMapSeededHash (F.eval pk) (ProbComp.eval seed) hash)
        (uniformMapSeededUniform (F.eval pk) (ProbComp.eval seed)) ≤
      Real.sqrt ((Fintype.card Output : ℝ) * F.lossyImageBound / Fintype.card X) / 2 :=
  hhash.leftover_hash_of_card_image_le (F.card_image_lossy pk hpk)

/-- Postprocessing `closeTo_lossy_eval_hash` by any randomized Boolean distinguisher bounds its
`Game.advantage`, without requiring finiteness of `Y` or `Seed`. -/
private theorem advantage_lossy_eval_hash_bind_le [Nonempty X]
    {Seed Output : Type} [Fintype Output] [Nonempty Output]
    (F : LossyTrapdoorFunction PK SK X Y)
    {pk : PK} (hpk : pk ∈ (ProbComp.eval F.sampleLossy).support)
    {seed : ProbComp Seed} {hash : Seed → X → Output}
    (hhash : IsTwoUniversal (ProbComp.eval seed) hash)
    (test : Y × Seed × Output → Game) :
    (Game.advantage ((uniformMapSeededHash (F.eval pk) (ProbComp.eval seed) hash).bind test)
        ((uniformMapSeededUniform (F.eval pk) (ProbComp.eval seed)).bind test) : ℝ) ≤
      Real.sqrt ((Fintype.card Output : ℝ) * F.lossyImageBound / Fintype.card X) / 2 := by
  have hle := Game.coe_advantage_bind_le_of_closeTo (F.closeTo_lossy_eval_hash hpk hhash) test
  have hnonneg :
      0 ≤ Real.sqrt ((Fintype.card Output : ℝ) * F.lossyImageBound / Fintype.card X) / 2 := by
    positivity
  rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hnonneg] at hle

end LossyTrapdoorFunction

/-! ### Canonical `PKE` and `Commitment.Scheme` from any `LossyTrapdoorFunction` -/

/-- Public key for the LTDF-based encryption and commitment schemes: a function evaluation key
together with a two-universal hash seed. -/
structure LtdfPublicKey (PK Seed : Type) where
  /-- Underlying LTDF public key. -/
  pk : PK
  /-- Public two-universal hash seed. -/
  seed : Seed

section RecordEncodings

variable {PK Seed Y M C O : Type}

/-- Encoding of `LtdfPublicKey PK Seed` as the framed pair `(pk, seed)`. -/
enc_structure encLtdfPublicKey (encPK : PK ↪ List Bool) (encSeed : Seed ↪ List Bool) :
    LtdfPublicKey PK Seed where
  pk : encPK,
  seed : encSeed

/-- Secret key for the LTDF-based encryption scheme: an injective-branch trapdoor together with
the hash seed. -/
structure LtdfSecretKey (SK Seed : Type) where
  /-- Underlying LTDF trapdoor inversion key. -/
  sk : SK
  /-- Public two-universal hash seed retained for decryption. -/
  seed : Seed

/-- Ciphertext or commitment value `(image, masked)` produced by evaluating the LTDF on `x` and
masking the message with `hash s x`. -/
structure LtdfCiphertext (Y M : Type) where
  /-- Trapdoor function evaluation `F.eval pk x`. -/
  image : Y
  /-- Masked message `hash s x + m`. -/
  masked : M
  deriving DecidableEq

/-- Encoding of `LtdfCiphertext Y M` as the framed pair `(image, masked)`. -/
enc_structure encLtdfCiphertext (encY : Y ↪ List Bool) (encM : M ↪ List Bool) :
    LtdfCiphertext Y M where
  image : encY,
  masked : encM

/-- Encoding of `Commitment.BindingCollision M C O` as the framed tuple
`(commitment, msg₀, opening₀, msg₁, opening₁)`. -/
enc_structure encBindingCollision (encM : M ↪ List Bool) (encC : C ↪ List Bool)
    (encO : O ↪ List Bool) : Commitment.BindingCollision M C O where
  commitment : encC,
  msg₀ : encM,
  opening₀ : encO,
  msg₁ : encM,
  opening₁ : encO

end RecordEncodings

section LtdfConstructions

variable {PK SK X Y Seed M : Type} [Fintype X] [DecidableEq Y]

/-- Peikert-Waters LTDF public-key encryption scheme packaged as a `Cslib.Crypto.PKE`
([PeikertWaters2008], locator not verified against primary PDF; [BonehShoup2023], Section 11.2,
Definition 11.1): `keyGen` samples `(pk, sk) ← F.sampleInj` and an independent hash seed
`s ← seed`; `encrypt` draws `x ← sampleX` and outputs `(F.eval pub.pk x, hash pub.seed x + m)`;
`decrypt` inverts `ct.image` with `sec.sk` and unmasks `-hash sec.seed x + ct.masked`.

Parameterizing `encrypt` by an explicit sampler `sampleX : ProbComp X` supports both exact
power-of-two uniform sampling (`$ᵗ X`, `δ = 0`) and approximate fair-coin modular samplers such as
`ProbComp.sampleModNat` on odd-modulus domains `ZMod q`. -/
@[expose] def ltdfPKE [Add M] [Neg M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) :
    PKE (LtdfPublicKey PK Seed) (LtdfSecretKey SK Seed) M (LtdfCiphertext Y M) where
  keyGen := do
    let keys ← F.sampleInj
    let s ← seed
    return (⟨keys.1, s⟩, ⟨keys.2, s⟩)
  encrypt pub m := do
    let x ← sampleX
    return ⟨F.eval pub.pk x, hash pub.seed x + m⟩
  decrypt sec ct := some (-hash sec.seed (F.invert sec.sk ct.image) + ct.masked)

/-- **Perfect decryption correctness** (`PKE.Correct`) for `ltdfPKE`: every ciphertext produced
under a supported injective key pair decrypts back to `some m`, for any domain sampler `sampleX`. -/
theorem ltdfPKE_correct [AddGroup M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) :
    (ltdfPKE F seed hash sampleX).Correct := by
  intro keys hkeys m ct hct
  supp_cases hkeys [ltdfPKE] with ⟨k, hk, s, -, rfl⟩
  supp_cases hct [ltdfPKE] with ⟨x, -, rfl⟩
  simp only [ltdfPKE, F.invert_eval k hk x, neg_add_cancel_left]

/-- Explicit tight key-distinguishing `ProbComp` reduction turning an IND-CPA adversary `A` against
`ltdfPKE F seed hash sampleX` into a single distinguisher between `F.sampleInj` and `F.sampleLossy`
(zero query-factor loss). -/
@[expose] noncomputable def ltdfIndCpaReduction {σ : Type} [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) : Experiment := do
  let bit ← $ᵗ Bool
  let s ← seed
  let guess ← lrExperiment (fun _ _ _ => true)
    (fun pub m => do
      let x ← sampleX
      return ⟨F.eval pub.pk x, hash pub.seed x + m⟩)
    A bit ⟨pk, s⟩
  return (guess ^^ bit)

/-- `ltdfIndCpaReduction` is strict PPT (`IsPPTOn`) whenever seed sampling, domain sampling
`sampleX`, `F.eval`, `hash`, group addition on `M`, and both stages of `A` are efficient.

Note: because fair-coin clocked Turing machines assign dyadic output probabilities `m / 2 ^ τ`,
the exact uniform choice `sampleX := $ᵗ X` satisfies `hsampleX` only when `Fintype.card X` is a
power of two (see `manual/programs-crypto-and-probability/programs-and-realization.md`); for
odd-modulus domains such as `ZMod q`, pass a bounded fair-coin sampler such as
`ProbComp.sampleModNat` and account for its `CloseTo` distance `δ` in
`ltdfPKE_cpaExperiment_advantage_le`. -/
theorem isPPTOn_ltdfIndCpaReduction {σ : Type} [Add M]
    {encPK : PK ↪ List Bool} {encSeed : Seed ↪ List Bool} {encX : X ↪ List Bool}
    {encY : Y ↪ List Bool} {encM : M ↪ List Bool} {encσ : σ ↪ List Bool}
    {F : LossyTrapdoorFunction PK SK X Y} {seed : ProbComp Seed} {hash : Seed → X → M}
    {sampleX : ProbComp X}
    {A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ}
    (hseed : IsPPTOn encUnit encSeed (fun _ => seed))
    (hsampleX : IsPPTOn encUnit encX (fun _ => sampleX))
    (heval : ComputableInPolyTime (fun p : PK × X => F.eval p.1 p.2) (encProd encPK encX) encY)
    (hhash : ComputableInPolyTime (fun p : Seed × X => hash p.1 p.2) (encProd encSeed encX) encM)
    (hadd : ComputableInPolyTime (fun p : M × M => p.1 + p.2) (encProd encM encM) encM)
    (hchoose : IsPPTOn (encLtdfPublicKey encPK encSeed) (encProd (encMessagePair encM) encσ)
      A.choose)
    (hguess : IsPPTOn (encProd encσ (encLtdfCiphertext encY encM)) encBool
      (fun p => A.guess p.1 p.2)) :
    IsPPTOn encPK encBool (ltdfIndCpaReduction F seed hash sampleX A) := by
  have _ := isPPTOn_uniform_bool encPK
  have _ : ComputableInPolyTime (fun p : MessagePair M × Bool => p.1.select p.2)
      (encProd (encMessagePair encM) encBool) encM := by
    rw [show (fun p : MessagePair M × Bool => p.1.select p.2) =
        fun p => if p.2 then p.1.msg₁ else p.1.msg₀ from funext fun ⟨_, b⟩ => by cases b <;> rfl]
    realize_ppt
  realize_ppt [ltdfIndCpaReduction, lrExperiment]

/-- Shared lossy-key left-or-right hybrid experiment underlying both `ltdfCommitment` adaptive
hiding and the lossy hybrid of `ltdfPKE.cpaExperiment`. -/
private def ltdfLossyLrExperiment {σ : Type} [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (bit : Bool) : Experiment := do
  let pk ← F.sampleLossy
  let s ← seed
  lrExperiment (fun _ _ _ => true)
    (fun pub m => do
      let x ← sampleX
      return ⟨F.eval pub.pk x, hash pub.seed x + m⟩)
    A bit ⟨pk, s⟩

/-- Ideal masked encryption using an independent uniform mask `u ← M` instead of `hash s x`. -/
private noncomputable def ltdfUniformMaskGame {σ : Type} [Nonempty X] [Fintype M] [Nonempty M]
    [Add M] (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) (bit : Bool) : Game :=
  (uniformMapSeededUniform (F.eval pk) (ProbComp.eval seed)).bind fun ⟨y, s, u⟩ =>
    (ProbComp.eval (A.choose ⟨pk, s⟩)).bind fun ⟨pair, st⟩ =>
      ProbComp.eval (A.guess st ⟨y, u + pair.select bit⟩)

/-- For a fixed key `pk`, the one-sided LR experiment under `seed` and exact `$ᵗ X` equals running
the randomized postprocessing test on `uniformMapSeededHash (F.eval pk) (ProbComp.eval seed) hash`.
-/
private theorem ltdfLrForKey_eq_bind_uniformMapSeededHash {σ : Type} [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) (bit : Bool) :
    ((ProbComp.eval seed).bind fun s =>
        ProbComp.eval (lrExperiment (fun _ _ _ => true)
          (fun pub m => do
            let x ← $ᵗ X
            return ⟨F.eval pub.pk x, hash pub.seed x + m⟩)
          A bit ⟨pk, s⟩)) =
      (uniformMapSeededHash (F.eval pk) (ProbComp.eval seed) hash).bind fun ⟨y, s, z⟩ =>
        (ProbComp.eval (A.choose ⟨pk, s⟩)).bind fun ⟨pair, st⟩ =>
          ProbComp.eval (A.guess st ⟨y, z + pair.select bit⟩) := by
  simp only [uniformMapSeededHash, eval_lrExperiment, ProbComp.eval_uniform, pmf_norm, ↓reduceIte]
  pmf_swap

/-- In the uniform-mask ideal hybrid, adding `pair.select bit` on the right of a fresh uniform mask
`u : M` yields a distribution completely independent of `bit`. -/
private theorem ltdfUniformMaskGame_false_eq_true {σ : Type} [Nonempty X] [Fintype M] [Nonempty M]
    [Add M] [IsRightCancelAdd M] (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (pk : PK) :
    ltdfUniformMaskGame F seed A pk false = ltdfUniformMaskGame F seed A pk true := by
  have hshift (bit : Bool) :
      ltdfUniformMaskGame F seed A pk bit =
        (PMF.uniformOfFintype X).bind fun x =>
          (ProbComp.eval seed).bind fun s =>
            (ProbComp.eval (A.choose ⟨pk, s⟩)).bind fun ⟨pair, st⟩ =>
              (PMF.uniformOfFintype M).bind fun u =>
                ProbComp.eval (A.guess st ⟨F.eval pk x, u⟩) := by
    simp only [ltdfUniformMaskGame, uniformMapSeededUniform, pmf_norm]
    pmf_swap with x s pair_st
    relabel_uniform (· + pair_st.1.select bit)
  rw [hshift false, hshift true]

/-- Replacing `sampleX` with exact `$ᵗ X` inside `ltdfLossyLrExperiment` shifts the experiment by
at most the `CloseTo` distance `δ`. -/
private theorem ltdfLossyLrExperiment_sample_advantage_le {σ : Type} [Nonempty X] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) {δ : ℝ≥0}
    (hclose : CloseTo (ProbComp.eval sampleX) (PMF.uniformOfFintype X) δ)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ)
    (bit : Bool) :
    Experiment.advantage (ltdfLossyLrExperiment F seed hash sampleX A bit)
      (ltdfLossyLrExperiment F seed hash ($ᵗ X) A bit) ≤ δ := by
  simp only [Experiment.advantage, ltdfLossyLrExperiment, eval_lrExperiment, ProbComp.eval_uniform,
    pmf_norm, ↓reduceIte]
  peel_binds pk
  peel_binds s
  peel_binds pair_st
  exact Game.advantage_bind_le_of_closeTo hclose _

/-- Shared statistical hiding proof on lossy keys under exact uniform `$ᵗ X`. -/
private theorem ltdfLossyLrExperiment_uniform_advantage_le {σ : Type} [Nonempty X]
    [Add M] [IsRightCancelAdd M] [Fintype M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (hhash : IsTwoUniversal (ProbComp.eval seed) hash)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ) :
    (Experiment.advantage (ltdfLossyLrExperiment F seed hash ($ᵗ X) A false)
        (ltdfLossyLrExperiment F seed hash ($ᵗ X) A true) : ℝ) ≤
      Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) := by
  have : Nonempty M :=
    ⟨hash (ProbComp.eval seed).support_nonempty.some (Classical.arbitrary X)⟩
  simp only [Experiment.advantage, ltdfLossyLrExperiment, pmf_norm]
  peel_binds pk
  have hhop (bit : Bool) :
      (Game.advantage
          ((ProbComp.eval seed).bind fun s =>
            ProbComp.eval (lrExperiment (fun _ _ _ => true)
              (fun pub m => do
                let x ← $ᵗ X
                return ⟨F.eval pub.pk x, hash pub.seed x + m⟩)
              A bit ⟨pk, s⟩))
          (ltdfUniformMaskGame F seed A pk bit) : ℝ) ≤
        Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) / 2 := by
    rw [ltdfLrForKey_eq_bind_uniformMapSeededHash]
    exact F.advantage_lossy_eval_hash_bind_le pk_mem hhash _
  game_trans [ltdfUniformMaskGame F seed A pk false, ltdfUniformMaskGame F seed A pk true]
    using [hhop false, ltdfUniformMaskGame_false_eq_true F seed A pk, hhop true]

/-- Shared statistical hiding proof on lossy keys with an explicit domain sampler `sampleX`
within `CloseTo` distance `δ` of uniform: against any (even computationally unbounded) two-stage
adversary `A`, the left-or-right advantage is at most
`2 · δ + √(|M| · F.lossyImageBound / |X|)`. -/
private theorem ltdfLossyLrExperiment_advantage_le {σ : Type} [Nonempty X]
    [Add M] [IsRightCancelAdd M] [Fintype M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) {δ : ℝ≥0}
    (hhash : IsTwoUniversal (ProbComp.eval seed) hash)
    (hclose : CloseTo (ProbComp.eval sampleX) (PMF.uniformOfFintype X) δ)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ) :
    (Experiment.advantage (ltdfLossyLrExperiment F seed hash sampleX A false)
        (ltdfLossyLrExperiment F seed hash sampleX A true) : ℝ) ≤
      2 * (δ : ℝ) + Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) := by
  have hhop (bit : Bool) :
      (Game.advantage (ProbComp.eval (ltdfLossyLrExperiment F seed hash sampleX A bit))
          (ProbComp.eval (ltdfLossyLrExperiment F seed hash ($ᵗ X) A bit)) : ℝ) ≤ (δ : ℝ) := by
    exact_mod_cast ltdfLossyLrExperiment_sample_advantage_le F seed hash sampleX hclose A bit
  have hunif :
      (Game.advantage (ProbComp.eval (ltdfLossyLrExperiment F seed hash ($ᵗ X) A false))
          (ProbComp.eval (ltdfLossyLrExperiment F seed hash ($ᵗ X) A true)) : ℝ) ≤
        Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) :=
    ltdfLossyLrExperiment_uniform_advantage_le F seed hash hhash A
  rw [Experiment.advantage]
  game_trans [ProbComp.eval (ltdfLossyLrExperiment F seed hash ($ᵗ X) A false),
    ProbComp.eval (ltdfLossyLrExperiment F seed hash ($ᵗ X) A true)]
    using [hhop false, hunif, hhop true]

/-- **Tight IND-CPA reduction for Peikert-Waters LTDF public-key encryption** (concrete
single-instance bound, a step after [PeikertWaters2008], locator not verified against primary PDF;
[BonehShoup2023], Section 11.2, Attack Game 11.1). Against any two-stage adversary `A`, the
`PKE.cpaExperiment` advantage of `ltdfPKE F seed hash sampleX` is bounded by twice the
key-indistinguishability advantage of `ltdfIndCpaReduction F seed hash sampleX A` (certified
`IsPPTOn` via `isPPTOn_ltdfIndCpaReduction` whenever `sampleX` is fair-coin realizable; exact
`$ᵗ X` requires `|X|` to be a power of two) plus `2 · δ` (for `sampleX` within `CloseTo` distance
`δ` of uniform on `X`) plus `√(|M| · F.lossyImageBound / |X|)`. Concrete DDH/LWE instantiations
and asymptotic security theorems are tracked in #18292. -/
theorem ltdfPKE_cpaExperiment_advantage_le {σ : Type} [Nonempty X]
    [Add M] [Neg M] [IsRightCancelAdd M] [Fintype M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) {δ : ℝ≥0}
    (hhash : IsTwoUniversal (ProbComp.eval seed) hash)
    (hclose : CloseTo (ProbComp.eval sampleX) (PMF.uniformOfFintype X) δ)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ) :
    (Experiment.advantage
        ((ltdfPKE F seed hash sampleX).cpaExperiment (fun _ _ _ => true) A false)
        ((ltdfPKE F seed hash sampleX).cpaExperiment (fun _ _ _ => true) A true) : ℝ) ≤
      2 * Experiment.advantage
        (F.keyIndExperimentInj (ltdfIndCpaReduction F seed hash sampleX A))
        (F.keyIndExperimentLossy (ltdfIndCpaReduction F seed hash sampleX A)) +
      2 * (δ : ℝ) +
      Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) := by
  have hinj :
      ((PMF.uniformOfFintype Bool).bind fun bit =>
          (ProbComp.eval
            ((ltdfPKE F seed hash sampleX).cpaExperiment (fun _ _ _ => true) A bit)).map
            (fun guess => guess ^^ bit)) =
        ProbComp.eval (F.keyIndExperimentInj (ltdfIndCpaReduction F seed hash sampleX A)) := by
    simp only [PKE.cpaExperiment, ltdfPKE, LossyTrapdoorFunction.keyIndExperimentInj,
      ltdfIndCpaReduction, ProbComp.eval_uniform, pmf_norm]
    pmf_swap
  have hlossy :
      ((PMF.uniformOfFintype Bool).bind fun bit =>
          (ProbComp.eval (ltdfLossyLrExperiment F seed hash sampleX A bit)).map
            (fun guess => guess ^^ bit)) =
        ProbComp.eval (F.keyIndExperimentLossy (ltdfIndCpaReduction F seed hash sampleX A)) := by
    simp only [ltdfLossyLrExperiment, LossyTrapdoorFunction.keyIndExperimentLossy,
      ltdfIndCpaReduction, ProbComp.eval_uniform, pmf_norm]
    pmf_swap
  have htwo := Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => ProbComp.eval
      ((ltdfPKE F seed hash sampleX).cpaExperiment (fun _ _ _ => true) A bit))
    (fun bit => ProbComp.eval (ltdfLossyLrExperiment F seed hash sampleX A bit))
  rw [hinj, hlossy] at htwo
  have htwoR :
      (Experiment.advantage
          ((ltdfPKE F seed hash sampleX).cpaExperiment (fun _ _ _ => true) A false)
          ((ltdfPKE F seed hash sampleX).cpaExperiment (fun _ _ _ => true) A true) : ℝ) ≤
        2 * Experiment.advantage
          (F.keyIndExperimentInj (ltdfIndCpaReduction F seed hash sampleX A))
          (F.keyIndExperimentLossy (ltdfIndCpaReduction F seed hash sampleX A)) +
        Experiment.advantage
          (ltdfLossyLrExperiment F seed hash sampleX A false)
          (ltdfLossyLrExperiment F seed hash sampleX A true) := by
    exact_mod_cast htwo
  linarith [ltdfLossyLrExperiment_advantage_le F seed hash sampleX hhash hclose A]

/-! #### Canonical `Commitment.Scheme` from any `LossyTrapdoorFunction` -/

/-- Statistically hiding, computationally binding commitment scheme from any
`LossyTrapdoorFunction`, packaged as a `Cslib.Crypto.Commitment.Scheme` ([PeikertWaters2008],
locator not verified against primary PDF; [BonehShoup2023], Section 8.12, Definition 8.8): the
public CRS samples a lossy key `pk ← F.sampleLossy` and independent seed `s ← seed`; `commit`
draws `x ← sampleX` and outputs `((F.eval pub.pk x, hash pub.seed x + m), x)`; `verify` recomputes
the commitment. -/
@[expose] def ltdfCommitment [DecidableEq M] [Add M] [Nontrivial M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) :
    Commitment.Scheme (LtdfPublicKey PK Seed) M (LtdfCiphertext Y M) X where
  keyGen := do
    let pk ← F.sampleLossy
    let s ← seed
    return ⟨pk, s⟩
  commit pub m := do
    let x ← sampleX
    return (⟨F.eval pub.pk x, hash pub.seed x + m⟩, x)
  verify pub m c x := decide (c = ⟨F.eval pub.pk x, hash pub.seed x + m⟩)
  nontrivial_msg := exists_pair_ne M

/-- **Perfect commitment correctness** (`Commitment.Scheme.Correct`) for `ltdfCommitment`. -/
theorem ltdfCommitment_correct [DecidableEq M] [Add M] [Nontrivial M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) :
    (ltdfCommitment F seed hash sampleX).Correct := by
  intro pub _ m c x hcx
  supp_cases hcx [ltdfCommitment] with ⟨r, -, hr⟩
  rcases hr with ⟨rfl, rfl⟩
  simp [ltdfCommitment]

/-- **Unconditional adaptive statistical hiding** for `ltdfCommitment` in
`Commitment.Scheme.hidingExperiment` ([BonehShoup2023], Section 8.12, Definition 8.8): against any
(even computationally unbounded) two-stage adversary `A`, the adaptive left-or-right hiding
advantage on lossy public parameters with `sampleX` within `CloseTo` distance `δ` of uniform is at
most `2 · δ + √(|M| · F.lossyImageBound / |X|)`. -/
theorem ltdfCommitment_hidingExperiment_advantage_le {σ : Type}
    [Nonempty X] [Add M] [IsRightCancelAdd M] [Fintype M] [DecidableEq M] [Nontrivial M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X) {δ : ℝ≥0}
    (hhash : IsTwoUniversal (ProbComp.eval seed) hash)
    (hclose : CloseTo (ProbComp.eval sampleX) (PMF.uniformOfFintype X) δ)
    (A : TwoStage (LtdfPublicKey PK Seed) (MessagePair M) (LtdfCiphertext Y M) Bool σ) :
    (Experiment.advantage
        ((ltdfCommitment F seed hash sampleX).hidingExperiment A false)
        ((ltdfCommitment F seed hash sampleX).hidingExperiment A true) : ℝ) ≤
      2 * (δ : ℝ) + Real.sqrt ((Fintype.card M : ℝ) * F.lossyImageBound / Fintype.card X) := by
  have heq (bit : Bool) :
      ProbComp.eval ((ltdfCommitment F seed hash sampleX).hidingExperiment A bit) =
        ProbComp.eval (ltdfLossyLrExperiment F seed hash sampleX A bit) := by
    simp only [Commitment.Scheme.hidingExperiment, Commitment.Scheme.commitment, ltdfCommitment,
      ltdfLossyLrExperiment, eval_lrExperiment, pmf_norm, ↓reduceIte]
  simpa only [Experiment.advantage, heq] using
    ltdfLossyLrExperiment_advantage_le F seed hash sampleX hhash hclose A

/-- No valid binding collision exists under `ltdfCommitment` for any key whose evaluation function
is injective. -/
private theorem isBindingCollision_ltdfCommitment_eq_false_of_injective
    [DecidableEq M] [Add M] [IsLeftCancelAdd M]
    (F : LossyTrapdoorFunction PK SK X Y) (hash : Seed → X → M)
    {pub : LtdfPublicKey PK Seed} (hinj : Function.Injective (F.eval pub.pk))
    (out : Commitment.BindingCollision M (LtdfCiphertext Y M) X) :
    (decide (out.msg₀ ≠ out.msg₁) &&
      decide (out.commitment =
        ⟨F.eval pub.pk out.opening₀, hash pub.seed out.opening₀ + out.msg₀⟩) &&
      decide (out.commitment =
        ⟨F.eval pub.pk out.opening₁, hash pub.seed out.opening₁ + out.msg₁⟩)) =
      false := by
  by_contra hne
  have htrue :
      (decide (out.msg₀ ≠ out.msg₁) &&
        decide (out.commitment =
          ⟨F.eval pub.pk out.opening₀, hash pub.seed out.opening₀ + out.msg₀⟩) &&
        decide (out.commitment =
          ⟨F.eval pub.pk out.opening₁, hash pub.seed out.opening₁ + out.msg₁⟩)) = true :=
    Bool.eq_true_of_not_eq_false hne
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
  rcases htrue with ⟨⟨hmsg, hc₀⟩, hc₁⟩
  have heq :
      (⟨F.eval pub.pk out.opening₀, hash pub.seed out.opening₀ + out.msg₀⟩ : LtdfCiphertext Y M) =
      ⟨F.eval pub.pk out.opening₁, hash pub.seed out.opening₁ + out.msg₁⟩ := hc₀.symm.trans hc₁
  have hx : out.opening₀ = out.opening₁ := hinj (congrArg LtdfCiphertext.image heq)
  have hm : hash pub.seed out.opening₀ + out.msg₀ = hash pub.seed out.opening₀ + out.msg₁ := by
    simpa only [hx] using congrArg LtdfCiphertext.masked heq
  exact hmsg (add_left_cancel hm)

/-- Explicit 1-to-1 key-distinguishing `ProbComp` reduction from a `Commitment.Scheme` binding
adversary `B` against `ltdfCommitment` to injective-vs-lossy key indistinguishability of `F`. -/
@[expose] def ltdfBindingReduction [DecidableEq M] [Add M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (B : LtdfPublicKey PK Seed →
      ProbComp (Commitment.BindingCollision M (LtdfCiphertext Y M) X))
    (pk : PK) : Experiment := do
  let s ← seed
  let out ← B ⟨pk, s⟩
  return decide (out.msg₀ ≠ out.msg₁) &&
    decide (out.commitment = ⟨F.eval pk out.opening₀, hash s out.opening₀ + out.msg₀⟩) &&
    decide (out.commitment = ⟨F.eval pk out.opening₁, hash s out.opening₁ + out.msg₁⟩)

/-- `ltdfBindingReduction` is strict PPT (`IsPPTOn`) whenever seed sampling, `F.eval`, `hash`,
group addition on `M`, and the binding adversary `B` are efficient. -/
theorem isPPTOn_ltdfBindingReduction [DecidableEq M] [Add M]
    {encPK : PK ↪ List Bool} {encSeed : Seed ↪ List Bool} {encX : X ↪ List Bool}
    {encY : Y ↪ List Bool} {encM : M ↪ List Bool}
    {F : LossyTrapdoorFunction PK SK X Y} {seed : ProbComp Seed} {hash : Seed → X → M}
    {B : LtdfPublicKey PK Seed →
      ProbComp (Commitment.BindingCollision M (LtdfCiphertext Y M) X)}
    (hseed : IsPPTOn encUnit encSeed (fun _ => seed))
    (heval : ComputableInPolyTime (fun p : PK × X => F.eval p.1 p.2) (encProd encPK encX) encY)
    (hhash : ComputableInPolyTime (fun p : Seed × X => hash p.1 p.2) (encProd encSeed encX) encM)
    (hadd : ComputableInPolyTime (fun p : M × M => p.1 + p.2) (encProd encM encM) encM)
    (hB : IsPPTOn (encLtdfPublicKey encPK encSeed)
      (encBindingCollision encM (encLtdfCiphertext encY encM) encX) B) :
    IsPPTOn encPK encBool (ltdfBindingReduction F seed hash B) := by
  realize_ppt [ltdfBindingReduction]

/-- On the injective branch, `ltdfBindingReduction` always outputs `false` (perfect binding on
injective keys). -/
theorem eval_keyIndExperimentInj_ltdfBindingReduction_eq_pure_false
    [DecidableEq M] [Add M] [IsLeftCancelAdd M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (B : LtdfPublicKey PK Seed →
      ProbComp (Commitment.BindingCollision M (LtdfCiphertext Y M) X)) :
    ProbComp.eval (F.keyIndExperimentInj (ltdfBindingReduction F seed hash B)) =
      PMF.pure false := by
  simp only [LossyTrapdoorFunction.keyIndExperimentInj, ltdfBindingReduction, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun out _ => ?_
  rw [isBindingCollision_ltdfCommitment_eq_false_of_injective F hash (pub := ⟨keys.1, s⟩)
    (F.eval_injective_of_mem_sampleInj hkeys) out]

/-- **Exact 1-to-1 tight computational binding** for `ltdfCommitment` in
`Commitment.Scheme.bindingExperiment` ([BonehShoup2023], Section 8.12, Definition 8.8; concrete
single-instance step after [PeikertWaters2008], locator not verified against primary PDF): for any
domain sampler `sampleX`, the binding success probability of any `B` equals the
key-indistinguishability advantage of the explicit `ProbComp` reduction
`ltdfBindingReduction F seed hash B` (certified `IsPPTOn` via `isPPTOn_ltdfBindingReduction`).
Concrete DDH/LWE instantiations are tracked in #18292. -/
theorem ltdfCommitment_bindingExperiment_succProbability_eq
    [DecidableEq M] [Add M] [IsLeftCancelAdd M] [Nontrivial M]
    (F : LossyTrapdoorFunction PK SK X Y) (seed : ProbComp Seed) (hash : Seed → X → M)
    (sampleX : ProbComp X)
    (B : LtdfPublicKey PK Seed →
      ProbComp (Commitment.BindingCollision M (LtdfCiphertext Y M) X)) :
    Experiment.succProbability ((ltdfCommitment F seed hash sampleX).bindingExperiment B) =
      Experiment.advantage
        (F.keyIndExperimentInj (ltdfBindingReduction F seed hash B))
        (F.keyIndExperimentLossy (ltdfBindingReduction F seed hash B)) := by
  have hlossy :
      ProbComp.eval (F.keyIndExperimentLossy (ltdfBindingReduction F seed hash B)) =
        ProbComp.eval ((ltdfCommitment F seed hash sampleX).bindingExperiment B) := by
    simp only [LossyTrapdoorFunction.keyIndExperimentLossy, ltdfBindingReduction,
      Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
      ltdfCommitment, pmf_norm]
  rw [Experiment.advantage, eval_keyIndExperimentInj_ltdfBindingReduction_eq_pure_false, hlossy,
    Game.advantage_pure_false_left]

end LtdfConstructions

/-! ### Lossy identification schemes built on `Protocols.SigmaProtocol` -/

/-- A 3-move lossy identification scheme (after [AbdallaFouqueLyubashevskyTibouchi2012], locator
not verified against primary PDF; [BonehShoup2023], Section 18.2 and Section 19.6) wrapping a
canonical `Protocols.SigmaProtocol` with `ProbComp` real and lossy key generation, honest
completeness on supported real keys (`complete`), and lossy soundness bound `lossySoundness`.
Concrete instantiations are tracked in #18292. -/
structure LossyIdentification (SK PK Cmt Ch Resp : Type) [Fintype Ch] [Nonempty Ch] where
  /-- Underlying 3-move Sigma protocol providing honest prover algorithms and verification. -/
  protocol : Protocols.SigmaProtocol SK PK Cmt Ch Resp
  /-- Key-generation program for real secret/public key pairs `(sk, pk)`. -/
  sampleReal : ProbComp (SK × PK)
  /-- Key-generation program for lossy public keys. -/
  sampleLossy : ProbComp PK
  /-- Honest completeness: every honest transcript under a supported real key pair is accepted. -/
  complete : ∀ keys ∈ (ProbComp.eval sampleReal).support, ∀ ch,
    ∀ tz ∈ (protocol.transcript keys.1 keys.2 ch).support, protocol.Accepts keys.2 tz.1 ch tz.2
  /-- Upper bound on the probability that a random challenge admits any accepting response under
  a lossy key and fixed commitment. -/
  lossySoundness : ℝ≥0
  /-- Lossy soundness: for every lossy key and commitment, the fraction of challenges admitting
  at least one accepting response is at most `lossySoundness`. -/
  lossy_accept_prob_le : ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
    Pr[PMF.uniformOfFintype Ch, {ch | ∃ resp, protocol.verify pk cmt ch resp = true}] ≤
      lossySoundness

namespace LossyIdentification

variable {SK PK Cmt Ch Resp : Type} [Fintype Ch] [Nonempty Ch]

/-- Challenge-counting proof discharging `lossy_accept_prob_le` for `ofCardBound`. -/
private theorem lossy_accept_prob_le_of_card_bound
    (protocol : Protocols.SigmaProtocol SK PK Cmt Ch Resp) (sampleLossy : ProbComp PK) (t : ℕ)
    (hcard : ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧
        ∀ ch, (∃ resp, protocol.verify pk cmt ch resp = true) → ch ∈ S) :
    ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
      Pr[PMF.uniformOfFintype Ch, {ch | ∃ resp, protocol.verify pk cmt ch resp = true}] ≤
        ((t : ℝ≥0) / Fintype.card Ch : ℝ≥0) := by
  classical
  intro pk hpk cmt
  obtain ⟨S, hScard, hS⟩ := hcard pk hpk cmt
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast]
  have hsub : (Finset.univ.filter fun ch : Ch =>
      ch ∈ {ch | ∃ resp, protocol.verify pk cmt ch resp = true}) ⊆ S :=
    fun ch hch => hS ch (Finset.mem_filter.mp hch).2
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans hScard)) (Nat.cast_nonneg _)

/-- Construct a `LossyIdentification` from a uniform upper bound `t` on the number of challenges
admitting an accepting response for each lossy key and commitment, yielding
`lossySoundness = t / |Ch|`. -/
noncomputable def ofCardBound (protocol : Protocols.SigmaProtocol SK PK Cmt Ch Resp)
    (sampleReal : ProbComp (SK × PK)) (sampleLossy : ProbComp PK)
    (complete : ∀ keys ∈ (ProbComp.eval sampleReal).support, ∀ ch,
      ∀ tz ∈ (protocol.transcript keys.1 keys.2 ch).support, protocol.Accepts keys.2 tz.1 ch tz.2)
    (t : ℕ)
    (hcard : ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧
        ∀ ch, (∃ resp, protocol.verify pk cmt ch resp = true) → ch ∈ S) :
    LossyIdentification SK PK Cmt Ch Resp where
  protocol := protocol
  sampleReal := sampleReal
  sampleLossy := sampleLossy
  complete := complete
  lossySoundness := (t : ℝ≥0) / Fintype.card Ch
  lossy_accept_prob_le := lossy_accept_prob_le_of_card_bound protocol sampleLossy t hcard

/-- The underlying Sigma protocol of `ofCardBound` is the supplied `protocol`. -/
@[simp, scoped grind =]
theorem ofCardBound_protocol (protocol : Protocols.SigmaProtocol SK PK Cmt Ch Resp)
    (sampleReal : ProbComp (SK × PK)) (sampleLossy : ProbComp PK)
    (complete : ∀ keys ∈ (ProbComp.eval sampleReal).support, ∀ ch,
      ∀ tz ∈ (protocol.transcript keys.1 keys.2 ch).support, protocol.Accepts keys.2 tz.1 ch tz.2)
    (t : ℕ)
    (hcard : ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧
        ∀ ch, (∃ resp, protocol.verify pk cmt ch resp = true) → ch ∈ S) :
    (ofCardBound protocol sampleReal sampleLossy complete t hcard).protocol = protocol := by
  rfl

/-- The real key-generation program of `ofCardBound` is the supplied `sampleReal`. -/
@[simp, scoped grind =]
theorem ofCardBound_sampleReal (protocol : Protocols.SigmaProtocol SK PK Cmt Ch Resp)
    (sampleReal : ProbComp (SK × PK)) (sampleLossy : ProbComp PK)
    (complete : ∀ keys ∈ (ProbComp.eval sampleReal).support, ∀ ch,
      ∀ tz ∈ (protocol.transcript keys.1 keys.2 ch).support, protocol.Accepts keys.2 tz.1 ch tz.2)
    (t : ℕ)
    (hcard : ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧
        ∀ ch, (∃ resp, protocol.verify pk cmt ch resp = true) → ch ∈ S) :
    (ofCardBound protocol sampleReal sampleLossy complete t hcard).sampleReal = sampleReal := by
  rfl

/-- The lossy key-generation program of `ofCardBound` is the supplied `sampleLossy`. -/
@[simp, scoped grind =]
theorem ofCardBound_sampleLossy (protocol : Protocols.SigmaProtocol SK PK Cmt Ch Resp)
    (sampleReal : ProbComp (SK × PK)) (sampleLossy : ProbComp PK)
    (complete : ∀ keys ∈ (ProbComp.eval sampleReal).support, ∀ ch,
      ∀ tz ∈ (protocol.transcript keys.1 keys.2 ch).support, protocol.Accepts keys.2 tz.1 ch tz.2)
    (t : ℕ)
    (hcard : ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧
        ∀ ch, (∃ resp, protocol.verify pk cmt ch resp = true) → ch ∈ S) :
    (ofCardBound protocol sampleReal sampleLossy complete t hcard).sampleLossy = sampleLossy := by
  rfl

/-- The lossy soundness bound of `ofCardBound` equals `t / |Ch|`. -/
@[simp, scoped grind =]
theorem ofCardBound_lossySoundness (protocol : Protocols.SigmaProtocol SK PK Cmt Ch Resp)
    (sampleReal : ProbComp (SK × PK)) (sampleLossy : ProbComp PK)
    (complete : ∀ keys ∈ (ProbComp.eval sampleReal).support, ∀ ch,
      ∀ tz ∈ (protocol.transcript keys.1 keys.2 ch).support, protocol.Accepts keys.2 tz.1 ch tz.2)
    (t : ℕ)
    (hcard : ∀ pk ∈ (ProbComp.eval sampleLossy).support, ∀ cmt : Cmt,
      ∃ S : Finset Ch, S.card ≤ t ∧
        ∀ ch, (∃ resp, protocol.verify pk cmt ch resp = true) → ch ∈ S) :
    (ofCardBound protocol sampleReal sampleLossy complete t hcard).lossySoundness =
      (t : ℝ≥0) / Fintype.card Ch := by
  rfl

/-- Direct impersonation experiment on real keys for a `ProbComp`-valued two-stage impersonator
`A : TwoStage PK Cmt Ch Resp σ` ([BonehShoup2023], Attack Game 18.1). -/
@[expose] noncomputable def impersonationExperiment {σ : Type}
    (I : LossyIdentification SK PK Cmt Ch Resp) (A : TwoStage PK Cmt Ch Resp σ) : Experiment := do
  let keys ← I.sampleReal
  let (cmt, st) ← A.choose keys.2
  let ch ← $ᵗ Ch
  let resp ← A.guess st ch
  return I.protocol.verify keys.2 cmt ch resp

/-- Evaluating `I.impersonationExperiment A` reproduces `I.protocol.directAttack` on the evaluated
key generator and impersonator distributions. -/
theorem eval_impersonationExperiment_eq_directAttack {σ : Type}
    (I : LossyIdentification SK PK Cmt Ch Resp) (A : TwoStage PK Cmt Ch Resp σ) :
    ProbComp.eval (I.impersonationExperiment A) =
      I.protocol.directAttack (ProbComp.eval I.sampleReal)
        ⟨σ, fun pk => ProbComp.eval (A.choose pk), fun st ch => ProbComp.eval (A.guess st ch)⟩ := by
  simp only [impersonationExperiment, Protocols.SigmaProtocol.directAttack, ProbComp.eval_uniform,
    pmf_norm]

/-- Real-key distinguishing experiment for a lossy identification scheme. -/
@[expose] def keyIndExperimentReal (I : LossyIdentification SK PK Cmt Ch Resp)
    (D : PK → Experiment) : Experiment := do
  let keys ← I.sampleReal
  D keys.2

/-- Lossy-key distinguishing experiment for a lossy identification scheme. -/
@[expose] def keyIndExperimentLossy (I : LossyIdentification SK PK Cmt Ch Resp)
    (D : PK → Experiment) : Experiment := do
  let pk ← I.sampleLossy
  D pk

/-- Explicit 1-to-1 key-distinguishing `ProbComp` reduction from a two-stage impersonator `A` using
an explicit challenge sampler `sampleCh : ProbComp Ch`: run the direct impersonation interaction
against the challenge public key `pk` and output the verifier's bit. -/
@[expose] def impersonationReduction {σ : Type}
    (I : LossyIdentification SK PK Cmt Ch Resp) (sampleCh : ProbComp Ch)
    (A : TwoStage PK Cmt Ch Resp σ) (pk : PK) : Experiment := do
  let (cmt, st) ← A.choose pk
  let ch ← sampleCh
  let resp ← A.guess st ch
  return I.protocol.verify pk cmt ch resp

/-- `I.impersonationReduction sampleCh A` is strict PPT (`IsPPTOn`) whenever challenge sampling
`sampleCh`, `I.protocol.verify`, and both stages of `A` are efficient.

Note: because fair-coin clocked Turing machines assign dyadic output probabilities `m / 2 ^ τ`,
the exact uniform choice `sampleCh := $ᵗ Ch` satisfies `hsampleCh` only when `Fintype.card Ch` is
a power of two (see `manual/programs-crypto-and-probability/programs-and-realization.md`); for
odd-prime challenge spaces `ZMod q`, pass a bounded fair-coin sampler such as
`ProbComp.sampleModNat` and account for its `CloseTo` distance `δ` in
`succProbability_impersonationExperiment_le`. -/
theorem isPPTOn_impersonationReduction {σ : Type}
    {encPK : PK ↪ List Bool} {encCmt : Cmt ↪ List Bool} {encCh : Ch ↪ List Bool}
    {encResp : Resp ↪ List Bool} {encσ : σ ↪ List Bool}
    {I : LossyIdentification SK PK Cmt Ch Resp} {sampleCh : ProbComp Ch}
    {A : TwoStage PK Cmt Ch Resp σ}
    (hsampleCh : IsPPTOn encUnit encCh (fun _ => sampleCh))
    (hchoose : IsPPTOn encPK (encProd encCmt encσ) A.choose)
    (hguess : IsPPTOn (encProd encσ encCh) encResp (fun p => A.guess p.1 p.2))
    (hverify : ComputableInPolyTime
      (fun ⟨pk, cmt, ch, resp⟩ => I.protocol.verify pk cmt ch resp)
      (encProd encPK (encProd encCmt (encProd encCh encResp))) encBool) :
    IsPPTOn encPK encBool (I.impersonationReduction sampleCh A) := by
  realize_ppt [impersonationReduction]

/-- On any lossy key `pk` in the support of `I.sampleLossy`, any (even unbounded) impersonator
succeeds with probability at most `I.lossySoundness` under exact uniform challenges `$ᵗ Ch`. -/
private theorem succProbability_impersonationReduction_lossy_le {σ : Type}
    (I : LossyIdentification SK PK Cmt Ch Resp) (A : TwoStage PK Cmt Ch Resp σ)
    {pk : PK} (hpk : pk ∈ (ProbComp.eval I.sampleLossy).support) :
    Experiment.succProbability (I.impersonationReduction ($ᵗ Ch) A pk) ≤ I.lossySoundness := by
  classical
  simp only [Experiment.succProbability, impersonationReduction, ProbComp.eval_uniform, pmf_norm]
  refine Game.succProbability_bind_le_of_support (ProbComp.eval (A.choose pk)) _ fun ts _ => ?_
  have hle :
      Game.succProbability ((PMF.uniformOfFintype Ch).bind fun ch =>
          (ProbComp.eval (A.guess ts.2 ch)).map fun resp => I.protocol.verify pk ts.1 ch resp) ≤
        Game.succProbability ((PMF.uniformOfFintype Ch).map fun ch =>
          decide (∃ resp, I.protocol.verify pk ts.1 ch resp = true)) := by
    refine Game.succProbability_mono ?_
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_apply_mono_on_support (PMF.uniformOfFintype Ch) true fun ch _ => ?_
    by_cases hex : ∃ resp, I.protocol.verify pk ts.1 ch resp = true
    · simp only [decide_eq_true hex, PMF.pure_apply_self]
      exact PMF.coe_le_one _ _
    · have hzero : ((ProbComp.eval (A.guess ts.2 ch)).bind fun resp =>
          PMF.pure (I.protocol.verify pk ts.1 ch resp)) true = 0 := by
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun resp => ?_
        have hfalse : I.protocol.verify pk ts.1 ch resp = false :=
          Bool.eq_false_iff.mpr fun h => hex ⟨resp, h⟩
        simp [hfalse]
      simp [hzero]
  refine hle.trans ?_
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  have hmap := PMF.probability_map_decide_mem (PMF.uniformOfFintype Ch)
    {ch | ∃ resp, I.protocol.verify pk ts.1 ch resp = true}
  simpa only [PMF.monad_map_eq_map, Set.mem_ofPred_eq] using hmap.trans_le
    (I.lossy_accept_prob_le pk hpk ts.1)

/-- Replacing `sampleCh` by exact `$ᵗ Ch` inside `I.impersonationReduction` at any fixed key `pk`
changes the experiment by at most `δ`. -/
private theorem advantage_impersonationReduction_sample_le {σ : Type}
    (I : LossyIdentification SK PK Cmt Ch Resp) (sampleCh : ProbComp Ch) {δ : ℝ≥0}
    (hclose : CloseTo (ProbComp.eval sampleCh) (PMF.uniformOfFintype Ch) δ)
    (A : TwoStage PK Cmt Ch Resp σ) (pk : PK) :
    Experiment.advantage (I.impersonationReduction sampleCh A pk)
      (I.impersonationReduction ($ᵗ Ch) A pk) ≤ δ := by
  simp only [Experiment.advantage, impersonationReduction, ProbComp.eval_uniform, pmf_norm]
  peel_binds ts
  exact Game.advantage_bind_le_of_closeTo hclose _

/-- **Tight impersonation soundness for lossy identification** (concrete single-instance reduction
step without rewinding loss, after [AbdallaFouqueLyubashevskyTibouchi2012], locator not verified
against primary PDF; [BonehShoup2023], Section 18.3 (Attack Game 18.1, p. 720)). For any challenge
sampler `sampleCh` within `CloseTo` distance `δ` of uniform on `Ch`, the direct-impersonation
success probability of any `A` is at most the key-indistinguishability advantage of
`I.impersonationReduction sampleCh A` (certified `IsPPTOn` via `isPPTOn_impersonationReduction`
whenever `sampleCh` is fair-coin realizable; exact `$ᵗ Ch` requires `|Ch|` to be a power of two)
plus `I.lossySoundness + 2 · δ`. Concrete instantiations are tracked in #18292. -/
theorem succProbability_impersonationExperiment_le {σ : Type}
    (I : LossyIdentification SK PK Cmt Ch Resp) (sampleCh : ProbComp Ch) {δ : ℝ≥0}
    (hclose : CloseTo (ProbComp.eval sampleCh) (PMF.uniformOfFintype Ch) δ)
    (A : TwoStage PK Cmt Ch Resp σ) :
    Experiment.succProbability (I.impersonationExperiment A) ≤
      Experiment.advantage (I.keyIndExperimentReal (I.impersonationReduction sampleCh A))
        (I.keyIndExperimentLossy (I.impersonationReduction sampleCh A)) +
      I.lossySoundness + 2 * δ := by
  have hreal_unif :
      ProbComp.eval (I.keyIndExperimentReal (I.impersonationReduction ($ᵗ Ch) A)) =
        ProbComp.eval (I.impersonationExperiment A) := by
    simp only [keyIndExperimentReal, impersonationReduction, impersonationExperiment, pmf_norm]
  have hreal_hop :
      Experiment.advantage (I.impersonationExperiment A)
        (I.keyIndExperimentReal (I.impersonationReduction sampleCh A)) ≤ δ := by
    rw [Experiment.advantage, ← hreal_unif, Game.advantage_comm]
    simp only [keyIndExperimentReal, pmf_norm]
    peel_binds keys
    exact I.advantage_impersonationReduction_sample_le sampleCh hclose A keys.2
  have hlossy_hop :
      Experiment.advantage (I.keyIndExperimentLossy (I.impersonationReduction sampleCh A))
        (I.keyIndExperimentLossy (I.impersonationReduction ($ᵗ Ch) A)) ≤ δ := by
    simp only [Experiment.advantage, keyIndExperimentLossy, pmf_norm]
    peel_binds pk
    exact I.advantage_impersonationReduction_sample_le sampleCh hclose A pk
  have hlossy_unif :
      Experiment.succProbability (I.keyIndExperimentLossy (I.impersonationReduction ($ᵗ Ch) A)) ≤
        I.lossySoundness :=
    Experiment.succProbability_bind_le_of_support I.sampleLossy _ fun pk hpk =>
      I.succProbability_impersonationReduction_lossy_le A hpk
  have hlossy :
      Experiment.succProbability (I.keyIndExperimentLossy (I.impersonationReduction sampleCh A)) ≤
        I.lossySoundness + δ :=
    (Game.succProbability_le_add_of_advantage_le hlossy_hop).trans (add_le_add hlossy_unif le_rfl)
  have hstep₁ :
      Experiment.succProbability (I.keyIndExperimentReal (I.impersonationReduction sampleCh A)) ≤
        I.lossySoundness + δ +
        Experiment.advantage (I.keyIndExperimentReal (I.impersonationReduction sampleCh A))
          (I.keyIndExperimentLossy (I.impersonationReduction sampleCh A)) :=
    (Game.succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add hlossy le_rfl)
  have hstep₂ := (Game.succProbability_le_add_of_advantage_le hreal_hop).trans
    (add_le_add hstep₁ le_rfl)
  calc
    Experiment.succProbability (I.impersonationExperiment A)
      ≤ I.lossySoundness + δ +
          Experiment.advantage (I.keyIndExperimentReal (I.impersonationReduction sampleCh A))
            (I.keyIndExperimentLossy (I.impersonationReduction sampleCh A)) + δ := hstep₂
    _ = Experiment.advantage (I.keyIndExperimentReal (I.impersonationReduction sampleCh A))
          (I.keyIndExperimentLossy (I.impersonationReduction sampleCh A)) +
        I.lossySoundness + 2 * δ := by ring

end LossyIdentification

/-! ### Adaptive-to-selective complexity leveraging -/

/-- Outcome of an adaptive security experiment recording the target tag chosen by the adversary
together with its Boolean result (winning predicate in a search experiment or distinguishing bit in
a distinguishing experiment). -/
structure AdaptiveOutcome (Tag : Type) where
  /-- Target tag adaptively chosen during the experiment. -/
  target : Tag
  /-- Boolean outcome of the experiment. -/
  output : Bool

/-- A coupling between an adaptive `ProbComp` experiment `adaptive` and a target-parameterized
selective experiment family `selective : Tag → ProbComp (AdaptiveOutcome Tag)`: for each guessed
target `t`, the selective experiment has the same distribution on
`(if out.target = t then some out.output else none)` as `adaptive`. Black-box guessing
(`AdaptiveToSelective.ofAdaptive G`) is the constant case `selective := fun _ => G`. Concrete
IBE/VRF consumers (`BonehBoyenIBE`, `BBGHIBE`, `DodisYampolskiyVRF`) are tracked in #18292. -/
structure AdaptiveToSelective (Tag : Type) [DecidableEq Tag] where
  /-- Underlying adaptive experiment producing a target tag and Boolean outcome. -/
  adaptive : ProbComp (AdaptiveOutcome Tag)
  /-- Selective experiment family parameterized by the pre-committed guess `t : Tag`. -/
  selective : Tag → ProbComp (AdaptiveOutcome Tag)
  /-- Obliviousness on matching targets: conditioning on `out.target = t` (treating all other
  targets as `none`), `selective t` matches `adaptive`. -/
  agree_on_target : ∀ t : Tag,
    (ProbComp.eval (selective t)).map
        (fun out => if out.target = t then some out.output else none) =
      (ProbComp.eval adaptive).map
        (fun out => if out.target = t then some out.output else none)

namespace AdaptiveToSelective

variable {Tag : Type} [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- Canonical black-box `AdaptiveToSelective` wrapper where the selective experiment runs `G`
unchanged after sampling a uniform target guess. -/
@[expose] def ofAdaptive (G : ProbComp (AdaptiveOutcome Tag)) : AdaptiveToSelective Tag where
  adaptive := G
  selective := fun _ => G
  agree_on_target := fun _ => rfl

/-- Adaptive Boolean experiment obtained by projecting the Boolean outcome of `R.adaptive`. -/
@[expose] def adaptiveExperiment (R : AdaptiveToSelective Tag) : Experiment :=
  AdaptiveOutcome.output <$> R.adaptive

/-- Selective guessing experiment (abort outputs `false`): sample a uniform guess `t ← $ᵗ Tag`,
run `R.selective t`, and return `true` iff `out.target = t ∧ out.output = true`. -/
@[expose] noncomputable def selectiveGuessExperiment (R : AdaptiveToSelective Tag) :
    Experiment := do
  let guess ← $ᵗ Tag
  let out ← R.selective guess
  return decide (out.target = guess) && out.output

/-- Selective distinguishing experiment with fresh-coin abort: sample a uniform guess
`t ← $ᵗ Tag`, run `R.selective t`, return `out.output` when `out.target = t`, and return a fresh
fair coin when `out.target ≠ t`. -/
@[expose] noncomputable def selectiveCoinExperiment (R : AdaptiveToSelective Tag) :
    Experiment := do
  let guess ← $ᵗ Tag
  let out ← R.selective guess
  if out.target = guess then return out.output else $ᵗ Bool

omit [Fintype Tag] [Nonempty Tag] in
/-- Shared obliviousness transport: any `Option Bool → Game` continuation reading only
`if out.target = guess then some out.output else none` has the same distribution under
`R.selective guess` and `R.adaptive`. -/
private theorem eval_bind_selective_eq_adaptive (R : AdaptiveToSelective Tag)
    (f : Option Bool → Game) (guess : Tag) :
    ((ProbComp.eval (R.selective guess)).bind fun out =>
        f (if out.target = guess then some out.output else none)) =
      (ProbComp.eval R.adaptive).bind fun out =>
        f (if out.target = guess then some out.output else none) := by
  have hfactor (P : PMF (AdaptiveOutcome Tag)) :
      (P.bind fun out => f (if out.target = guess then some out.output else none)) =
        (P.map fun out => if out.target = guess then some out.output else none).bind f := by
    simp only [PMF.bind_map, Function.comp_def]
  rw [hfactor, hfactor, R.agree_on_target guess]

/-- Obliviousness on matching targets replaces `R.selective guess` by `R.adaptive` inside
`selectiveGuessExperiment`. -/
private theorem eval_selectiveGuessExperiment_eq_adaptive (R : AdaptiveToSelective Tag) :
    ProbComp.eval R.selectiveGuessExperiment =
      (PMF.uniformOfFintype Tag).bind fun guess =>
        (ProbComp.eval R.adaptive).bind fun out =>
          PMF.pure (decide (out.target = guess) && out.output) := by
  simp only [selectiveGuessExperiment, ProbComp.eval_uniform, pmf_norm]
  congr 1 with guess : 1
  have hpt (out : AdaptiveOutcome Tag) :
      PMF.pure (decide (out.target = guess) && out.output) =
        (fun o : Option Bool => PMF.pure (o.getD false))
          (if out.target = guess then some out.output else none) := by
    by_cases h : out.target = guess <;> simp [h]
  simp_rw [hpt]
  exact R.eval_bind_selective_eq_adaptive (fun o => PMF.pure (o.getD false)) guess

/-- Obliviousness on matching targets replaces `R.selective guess` by `R.adaptive` inside
`selectiveCoinExperiment`. -/
private theorem eval_selectiveCoinExperiment_eq_adaptive (R : AdaptiveToSelective Tag) :
    ProbComp.eval R.selectiveCoinExperiment =
      (PMF.uniformOfFintype Tag).bind fun guess =>
        (ProbComp.eval R.adaptive).bind fun out =>
          if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool := by
  simp only [selectiveCoinExperiment, ProbComp.eval_uniform, apply_ite ProbComp.eval, pmf_norm]
  congr 1 with guess : 1
  have hpt (out : AdaptiveOutcome Tag) :
      (if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool) =
        (fun o : Option Bool => o.elim (PMF.uniformOfFintype Bool) PMF.pure)
          (if out.target = guess then some out.output else none) := by
    by_cases h : out.target = guess <;> simp [h]
  simp_rw [hpt]
  exact R.eval_bind_selective_eq_adaptive
    (fun o => o.elim (PMF.uniformOfFintype Bool) PMF.pure) guess

/-- **Exact complexity-leveraging equality for adaptive search/winning experiments**: guessing a
uniform target in `Tag` scales the winning probability by exactly `1 / |Tag|`. -/
theorem succProbability_adaptiveExperiment_eq (R : AdaptiveToSelective Tag) :
    Experiment.succProbability R.adaptiveExperiment =
      (Fintype.card Tag : ℝ≥0) * Experiment.succProbability R.selectiveGuessExperiment := by
  have htrue :
      ProbComp.eval R.selectiveGuessExperiment true =
        (Fintype.card Tag : ENNReal)⁻¹ * ProbComp.eval R.adaptiveExperiment true := by
    have hcomm :
        ProbComp.eval R.selectiveGuessExperiment =
          (ProbComp.eval R.adaptive).bind fun out =>
            (PMF.uniformOfFintype Tag).map fun guess =>
              decide (out.target = guess) && out.output := by
      rw [eval_selectiveGuessExperiment_eq_adaptive]
      pmf_swap
    rw [hcomm, PMF.bind_apply, adaptiveExperiment, ProbComp.eval_map, PMF.map_apply,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun out => ?_
    cases hb : out.output
    · simp [PMF.map_apply]
    · simp only [Bool.and_true, ↓reduceIte, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
        true_eq_decide_iff]
      rw [Finset.sum_eq_single out.target]
      · simp [mul_comm]
      · intro t _ ht
        simp [Ne.symm ht]
      · intro h
        exact absurd (Finset.mem_univ _) h
  apply NNReal.coe_injective
  have hcard : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htrueR := congrArg ENNReal.toReal htrue
  ennreal_to_real at htrueR
  rw [NNReal.coe_mul, NNReal.coe_natCast, Experiment.coe_succProbability,
    Experiment.coe_succProbability, htrueR]
  field_simp [hcard]

/-- **Exact complexity-leveraging equality for distinguishing experiments (false-on-abort
reduction).** -/
theorem advantage_adaptiveExperiment_guess_eq (R₀ R₁ : AdaptiveToSelective Tag) :
    Experiment.advantage R₀.adaptiveExperiment R₁.adaptiveExperiment =
      (Fintype.card Tag : ℝ≥0) *
        Experiment.advantage R₀.selectiveGuessExperiment R₁.selectiveGuessExperiment := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_natCast, Experiment.coe_advantage, Experiment.coe_advantage,
    ← Experiment.coe_succProbability, ← Experiment.coe_succProbability,
    ← Experiment.coe_succProbability, ← Experiment.coe_succProbability,
    succProbability_adaptiveExperiment_eq R₀, succProbability_adaptiveExperiment_eq R₁]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, ← mul_sub, abs_mul, Nat.abs_cast]

/-- Real success probability of the fresh-coin-abort selective experiment: a convex combination of
`succProbability R.adaptiveExperiment` (weight `1 / |Tag|`) and `1 / 2` (weight
`1 - 1 / |Tag|`), evaluated in `ℝ≥0∞` before converting once to `ℝ`. -/
private theorem coe_succProbability_selectiveCoinExperiment (R : AdaptiveToSelective Tag) :
    (Experiment.succProbability R.selectiveCoinExperiment : ℝ) =
      (Experiment.succProbability R.adaptiveExperiment : ℝ) / Fintype.card Tag +
        (1 - (Fintype.card Tag : ℝ)⁻¹) / 2 := by
  have hcard0 : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcomm :
      ProbComp.eval R.selectiveCoinExperiment =
        (ProbComp.eval R.adaptive).bind fun out =>
          (PMF.uniformOfFintype Tag).bind fun guess =>
            if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool := by
    rw [eval_selectiveCoinExperiment_eq_adaptive]
    pmf_swap
  have hinner (out : AdaptiveOutcome Tag) :
      ((PMF.uniformOfFintype Tag).bind fun guess =>
          if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool) true =
        (Fintype.card Tag : ENNReal)⁻¹ * PMF.pure out.output true +
          ((Fintype.card Tag - 1 : ℕ) : ENNReal) * ((Fintype.card Tag : ENNReal)⁻¹ * 2⁻¹) := by
    rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ out.target)]
    simp only [PMF.uniformOfFintype_apply, ↓reduceIte]
    congr 1
    calc ∑ guess ∈ Finset.univ.erase out.target,
          (Fintype.card Tag : ENNReal)⁻¹ *
            (if out.target = guess then PMF.pure out.output else PMF.uniformOfFintype Bool) true
        = ∑ _guess ∈ Finset.univ.erase out.target,
            (Fintype.card Tag : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ :=
          Finset.sum_congr rfl fun guess hguess => by
            have hne : out.target ≠ guess := (Finset.mem_erase.mp hguess).1.symm
            simp [hne, PMF.uniformOfFintype_apply]
      _ = ((Fintype.card Tag - 1 : ℕ) : ENNReal) * ((Fintype.card Tag : ENNReal)⁻¹ * 2⁻¹) := by
          simp [Finset.card_erase_of_mem]
  have htrue :
      ProbComp.eval R.selectiveCoinExperiment true =
        (Fintype.card Tag : ENNReal)⁻¹ * ProbComp.eval R.adaptiveExperiment true +
          ((Fintype.card Tag - 1 : ℕ) : ENNReal) * ((Fintype.card Tag : ENNReal)⁻¹ * 2⁻¹) := by
    rw [hcomm, PMF.bind_apply, adaptiveExperiment, ProbComp.eval_map, PMF.map, PMF.bind_apply]
    simp_rw [hinner, mul_add, tsum_add, mul_left_comm _ (Fintype.card Tag : ENNReal)⁻¹,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Function.comp_def]
  have htrueR := congrArg ENNReal.toReal htrue
  have h1le : 1 ≤ Fintype.card Tag := Fintype.card_pos
  ennreal_to_real at htrueR
  rw [Nat.cast_sub h1le, Nat.cast_one] at htrueR
  rw [Experiment.coe_succProbability, Experiment.coe_succProbability, htrueR]
  field_simp [hcard0]

/-- **Exact complexity-leveraging equality for distinguishing experiments (fresh-coin-on-abort
reduction)**: for arbitrary `R₀, R₁`, guessing a uniform target and returning a fair coin on
mismatch scales distinguishing advantage by exactly `1 / |Tag|`. -/
theorem advantage_adaptiveExperiment_coin_eq (R₀ R₁ : AdaptiveToSelective Tag) :
    Experiment.advantage R₀.adaptiveExperiment R₁.adaptiveExperiment =
      (Fintype.card Tag : ℝ≥0) *
        Experiment.advantage R₀.selectiveCoinExperiment R₁.selectiveCoinExperiment := by
  apply NNReal.coe_injective
  have hcard0 : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [NNReal.coe_mul, NNReal.coe_natCast, Experiment.coe_advantage, Experiment.coe_advantage,
    ← Experiment.coe_succProbability, ← Experiment.coe_succProbability,
    ← Experiment.coe_succProbability, ← Experiment.coe_succProbability,
    coe_succProbability_selectiveCoinExperiment R₀,
    coe_succProbability_selectiveCoinExperiment R₁]
  have hsub :
      ((Experiment.succProbability R₀.adaptiveExperiment : ℝ) / Fintype.card Tag +
          (1 - (Fintype.card Tag : ℝ)⁻¹) / 2) -
        ((Experiment.succProbability R₁.adaptiveExperiment : ℝ) / Fintype.card Tag +
          (1 - (Fintype.card Tag : ℝ)⁻¹) / 2) =
      ((Experiment.succProbability R₀.adaptiveExperiment : ℝ) -
        Experiment.succProbability R₁.adaptiveExperiment) / Fintype.card Tag := by ring
  rw [hsub, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hcard0]

/-- **Exact complexity-leveraging equality for guessing bias**: because mismatch outputs a fair
coin, `selectiveCoinExperiment` also scales `Game.guessingAdvantage` (bias away from `1 / 2`) by
exactly `1 / |Tag|`. -/
theorem guessingAdvantage_adaptiveExperiment_eq (R : AdaptiveToSelective Tag) :
    Game.guessingAdvantage (ProbComp.eval R.adaptiveExperiment) =
      (Fintype.card Tag : ℝ≥0) *
        Game.guessingAdvantage (ProbComp.eval R.selectiveCoinExperiment) := by
  apply NNReal.coe_injective
  have hcard0 : (Fintype.card Tag : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_guessingAdvantage, Game.coe_guessingAdvantage,
    ← Experiment.succProbability, ← Experiment.succProbability,
    coe_succProbability_selectiveCoinExperiment R]
  have hsub :
      (Experiment.succProbability R.adaptiveExperiment : ℝ) / Fintype.card Tag +
          (1 - (Fintype.card Tag : ℝ)⁻¹) / 2 - 1 / 2 =
        ((Experiment.succProbability R.adaptiveExperiment : ℝ) - 1 / 2) / Fintype.card Tag := by
    field_simp [hcard0]
    ring
  rw [hsub, abs_div, Nat.abs_cast, mul_div_cancel₀ _ hcard0]

end AdaptiveToSelective

/-! ### Private non-vacuity and negative-attack witnesses -/

section FiniteWitnesses

/-- Concrete finite `LossyTrapdoorFunction` over `X = Y = ZMod 2 × ZMod 2`: injective key `true`
evaluates the identity with trivial trapdoor inversion, while lossy key `false` collapses all
inputs to `(0, 0)` with `lossyImageBound = 1`. -/
private def toyLtdf :
    LossyTrapdoorFunction Bool Unit (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) where
  sampleInj := pure (true, ())
  sampleLossy := pure false
  eval pk x := if pk then x else (0, 0)
  invert _ y := y
  lossyImageBound := 1
  invert_eval := by
    intro keys hkeys x
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rfl
  card_image_lossy := by
    intro pk hpk
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    decide

/-- Inner-product hash over `ZMod 2 × ZMod 2 → ZMod 2`, used to instantiate LTDF encryption and
commitments on `toyLtdf`. -/
private def toyInnerProdHash (s x : ZMod 2 × ZMod 2) : ZMod 2 :=
  s.1 * x.1 + s.2 * x.2

/-- `toyInnerProdHash` under a uniform seed is two-universal (`IsTwoUniversal`). -/
private theorem isTwoUniversal_toyInnerProdHash :
    IsTwoUniversal (ProbComp.eval ($ᵗ (ZMod 2 × ZMod 2))) toyInnerProdHash := by
  have hcard : ∀ x y : ZMod 2 × ZMod 2, x ≠ y →
      (Finset.univ.filter fun s : ZMod 2 × ZMod 2 =>
        toyInnerProdHash s x = toyInnerProdHash s y).card ≤ 2 := by
    decide
  have hu := IsUniversalHash.of_card_le hcard
  have heq : ((2 : ℕ) : ENNReal) / Fintype.card (ZMod 2 × ZMod 2) =
      (Fintype.card (ZMod 2) : ENNReal)⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ZMod.card]) (by simp [ZMod.card])).mp
    norm_num [ZMod.card]
  simpa only [ProbComp.eval_uniform, IsTwoUniversal, heq] using hu

/-- Non-vacuity check: on `(toyLtdf, toyInnerProdHash)`, both `ltdfPKE` and `ltdfCommitment` are
correct and the adaptive statistical hiding bound `√(1/2)` is strictly less than `1`. -/
private example {σ : Type}
    (A : TwoStage (LtdfPublicKey Bool (ZMod 2 × ZMod 2)) (MessagePair (ZMod 2))
      (LtdfCiphertext (ZMod 2 × ZMod 2) (ZMod 2)) Bool σ) :
    let uX : ProbComp (ZMod 2 × ZMod 2) := $ᵗ (ZMod 2 × ZMod 2)
    (ltdfPKE toyLtdf uX toyInnerProdHash uX).Correct ∧
      (ltdfCommitment toyLtdf uX toyInnerProdHash uX).Correct ∧
      (Experiment.advantage
          ((ltdfCommitment toyLtdf uX toyInnerProdHash uX).hidingExperiment A false)
          ((ltdfCommitment toyLtdf uX toyInnerProdHash uX).hidingExperiment A true) : ℝ) < 1 := by
  intro uX
  refine ⟨ltdfPKE_correct toyLtdf uX toyInnerProdHash uX,
    ltdfCommitment_correct toyLtdf uX toyInnerProdHash uX, ?_⟩
  have hclose : CloseTo (ProbComp.eval uX) (PMF.uniformOfFintype (ZMod 2 × ZMod 2)) (0 : ℝ≥0) := by
    rw [ProbComp.eval_uniform]
    exact CloseTo.refl _
  have hle := ltdfCommitment_hidingExperiment_advantage_le toyLtdf uX toyInnerProdHash uX
    isTwoUniversal_toyInnerProdHash hclose A
  simp only [NNReal.coe_zero, mul_zero, zero_add] at hle
  refine hle.trans_lt ?_
  have hlt : ((Fintype.card (ZMod 2) : ℝ) * toyLtdf.lossyImageBound /
      Fintype.card (ZMod 2 × ZMod 2)) < 1 := by
    norm_num [toyLtdf, ZMod.card]
  exact (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hlt)

/-- Word-level `LossyTrapdoorFunction` over infinite codomain `Y = List Bool`, witnessing that
`ltdfPKE_cpaExperiment_advantage_le` and `ltdfCommitment_hidingExperiment_advantage_le` require no
finiteness on `Y` or `Seed`. -/
private def toyWordLtdf : LossyTrapdoorFunction Bool Unit (ZMod 2 × ZMod 2) (List Bool) where
  sampleInj := pure (true, ())
  sampleLossy := pure false
  eval pk x := if pk then [decide (x.1 = 1), decide (x.2 = 1)] else []
  invert _ bs := (if bs.getD 0 false then 1 else 0, if bs.getD 1 false then 1 else 0)
  lossyImageBound := 1
  invert_eval keys hkeys x := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  card_image_lossy pk hpk := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    decide

/-- Word-level witness over infinite `Y = List Bool` and infinite `Seed = List Bool`, showing both
`ltdfPKE_cpaExperiment_advantage_le` and `ltdfCommitment_hidingExperiment_advantage_le` apply
without `[Finite Y]` or `[Finite Seed]`. -/
private example {σ : Type}
    (A : TwoStage (LtdfPublicKey Bool (List Bool)) (MessagePair (ZMod 2))
      (LtdfCiphertext (List Bool) (ZMod 2)) Bool σ) :
    let uX : ProbComp (ZMod 2 × ZMod 2) := $ᵗ (ZMod 2 × ZMod 2)
    let seed : ProbComp (List Bool) :=
      (fun s : ZMod 2 × ZMod 2 => [decide (s.1 = 1), decide (s.2 = 1)]) <$> uX
    let hash : List Bool → ZMod 2 × ZMod 2 → ZMod 2 := fun s x =>
      (if s.getD 0 false then 1 else 0) * x.1 + (if s.getD 1 false then 1 else 0) * x.2
    (Experiment.advantage
        ((ltdfPKE toyWordLtdf seed hash uX).cpaExperiment (fun _ _ _ => true) A false)
        ((ltdfPKE toyWordLtdf seed hash uX).cpaExperiment (fun _ _ _ => true) A true) : ℝ) ≤
      2 * Experiment.advantage
        (toyWordLtdf.keyIndExperimentInj (ltdfIndCpaReduction toyWordLtdf seed hash uX A))
        (toyWordLtdf.keyIndExperimentLossy (ltdfIndCpaReduction toyWordLtdf seed hash uX A)) +
      Real.sqrt ((Fintype.card (ZMod 2) : ℝ) * toyWordLtdf.lossyImageBound /
        Fintype.card (ZMod 2 × ZMod 2)) ∧
    (Experiment.advantage
        ((ltdfCommitment toyWordLtdf seed hash uX).hidingExperiment A false)
        ((ltdfCommitment toyWordLtdf seed hash uX).hidingExperiment A true) : ℝ) < 1 := by
  intro uX seed hash
  have hclose : CloseTo (ProbComp.eval uX) (PMF.uniformOfFintype (ZMod 2 × ZMod 2)) (0 : ℝ≥0) := by
    rw [ProbComp.eval_uniform]
    exact CloseTo.refl _
  have hhash : IsTwoUniversal (ProbComp.eval seed) hash := by
    intro x y hxy
    simp only [seed, uX, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun s : ZMod 2 × ZMod 2 => [decide (s.1 = 1), decide (s.2 = 1)]) ⁻¹'
          {s | hash s x = hash s y} = {s | toyInnerProdHash s x = toyInnerProdHash s y} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> rfl
    rw [hpre]
    exact isTwoUniversal_toyInnerProdHash x y hxy
  have hcpa := ltdfPKE_cpaExperiment_advantage_le toyWordLtdf seed hash uX hhash hclose A
  have hhide := ltdfCommitment_hidingExperiment_advantage_le toyWordLtdf seed hash uX hhash hclose A
  simp only [NNReal.coe_zero, mul_zero, add_zero, zero_add] at hcpa hhide
  refine ⟨hcpa, hhide.trans_lt ?_⟩
  have hlt : ((Fintype.card (ZMod 2) : ℝ) * toyWordLtdf.lossyImageBound /
      Fintype.card (ZMod 2 × ZMod 2)) < 1 := by
    norm_num [toyWordLtdf, ZMod.card]
  exact (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hlt)

/-- Concrete finite `LossyIdentification` witness over `Ch = Fin 4` with a complete honest prover:
real keys accept `resp = ch`, while lossy keys accept only `ch = 0`, giving non-trivial lossy
soundness `1 / 4 < 1`. -/
private noncomputable def toyLossyId : LossyIdentification Unit Bool Unit (Fin 4) (Fin 4) :=
  LossyIdentification.ofCardBound
    { State := Unit
      commit := fun _ _ => PMF.pure ((), ())
      respond := fun _ _ _ ch => ch
      verify := fun pk _ ch resp => if pk then decide (resp = ch) else decide (ch = 0) }
    (pure ((), true)) (pure false)
    (by
      intro keys hkeys ch tz htz
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
      subst hkeys
      simp only [Protocols.SigmaProtocol.transcript, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at htz
      subst htz
      simp [Protocols.SigmaProtocol.Accepts])
    1
    (by
      intro pk hpk _
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpk
      subst hpk
      refine ⟨{(0 : Fin 4)}, by rw [Finset.card_singleton], fun ch hch => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, exists_const] at hch
      exact Finset.mem_singleton.mpr hch)

/-- Non-vacuity check: `toyLossyId` exposes all four `ofCardBound` projections via `@[simp]`,
has non-trivial lossy soundness `1 / 4 < 1`, and bounds every impersonator's success probability
via `succProbability_impersonationExperiment_le`. -/
private example {σ : Type} (A : TwoStage Bool Unit (Fin 4) (Fin 4) σ) :
    toyLossyId.sampleReal = pure ((), true) ∧
      toyLossyId.sampleLossy = pure false ∧
      toyLossyId.protocol.verify false () 0 1 = true ∧
      toyLossyId.lossySoundness < 1 ∧
      Experiment.succProbability (toyLossyId.impersonationExperiment A) ≤
        Experiment.advantage
          (toyLossyId.keyIndExperimentReal (toyLossyId.impersonationReduction ($ᵗ (Fin 4)) A))
          (toyLossyId.keyIndExperimentLossy (toyLossyId.impersonationReduction ($ᵗ (Fin 4)) A)) +
          toyLossyId.lossySoundness := by
  have hclose : CloseTo (ProbComp.eval ($ᵗ (Fin 4))) (PMF.uniformOfFintype (Fin 4)) (0 : ℝ≥0) := by
    rw [ProbComp.eval_uniform]
    exact CloseTo.refl _
  have hbd := toyLossyId.succProbability_impersonationExperiment_le ($ᵗ (Fin 4)) hclose A
  simp only [mul_zero, add_zero] at hbd
  refine ⟨by simp [toyLossyId], by simp [toyLossyId], by simp [toyLossyId], ?_, hbd⟩
  simp only [toyLossyId, LossyIdentification.ofCardBound_lossySoundness, Fintype.card_fin]
  norm_num

/-- Concrete finite `AdaptiveToSelective` witness over `Tag = Fin 2` with a target-dependent
selective challenger that zeros out off-target outcomes while agreeing on matching targets. -/
private noncomputable def toyAdaptiveToSelective : AdaptiveToSelective (Fin 2) where
  adaptive := (fun t => ⟨t, true⟩) <$> $ᵗ (Fin 2)
  selective guess := (fun t => ⟨t, decide (t = guess)⟩) <$> $ᵗ (Fin 2)
  agree_on_target guess := by
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp, Function.comp_def]
    congr 1 with t : 1
    by_cases h : t = guess <;> simp [h]

/-- Non-vacuity check: on `toyAdaptiveToSelective` (target-dependent) and `ofAdaptive`
(black-box), `adaptiveExperiment` succeeds with probability `1` and `selectiveGuessExperiment`
succeeds with exact probability `1 / 2`. -/
private example :
    Experiment.succProbability toyAdaptiveToSelective.adaptiveExperiment = 1 ∧
      Experiment.succProbability toyAdaptiveToSelective.selectiveGuessExperiment = 2⁻¹ ∧
      Experiment.succProbability
        (AdaptiveToSelective.ofAdaptive toyAdaptiveToSelective.adaptive).selectiveGuessExperiment =
        2⁻¹ := by
  have hadapt : Experiment.succProbability toyAdaptiveToSelective.adaptiveExperiment = 1 := by
    have hmap : ProbComp.eval toyAdaptiveToSelective.adaptiveExperiment = PMF.pure true := by
      simp only [AdaptiveToSelective.adaptiveExperiment, toyAdaptiveToSelective, ProbComp.eval_map,
        ProbComp.eval_uniform, PMF.map_comp]
      exact PMF.map_const (PMF.uniformOfFintype (Fin 2)) true
    simp [Experiment.succProbability, hmap, Game.succProbability]
  have hhalf (R : AdaptiveToSelective (Fin 2))
      (h1 : Experiment.succProbability R.adaptiveExperiment = 1) :
      Experiment.succProbability R.selectiveGuessExperiment = 2⁻¹ := by
    have heq := R.succProbability_adaptiveExperiment_eq
    rw [h1, Fintype.card_fin] at heq
    apply NNReal.coe_injective
    have heqR : (1 : ℝ) = 2 * (Experiment.succProbability R.selectiveGuessExperiment : ℝ) := by
      exact_mod_cast heq
    rw [NNReal.coe_inv, NNReal.coe_ofNat]
    linarith
  exact ⟨hadapt, hhalf toyAdaptiveToSelective hadapt,
    hhalf (AdaptiveToSelective.ofAdaptive toyAdaptiveToSelective.adaptive) hadapt⟩

/-- A non-lossy TDF on `ZMod 2`: both branches use `eval () x = x`, so key indistinguishability
advantage is identically `0` and the identity hash is two-universal, yet `lossyImageBound = 2`
leaves zero entropy loss. -/
private def nonLossyLtdf : LossyTrapdoorFunction Unit Unit (ZMod 2) (ZMod 2) where
  sampleInj := pure ((), ())
  sampleLossy := pure ()
  eval _ x := x
  invert _ y := y
  lossyImageBound := 2
  invert_eval _ _ _ := rfl
  card_image_lossy _ _ := by decide

/-- Explicit IND-CPA / hiding adversary against `nonLossyLtdf` with the identity hash: chooses
`(0, 1)` and recovers the encrypted/committed message directly as `-ct.image + ct.masked`. -/
private def nonLossyIndCpaAdversary :
    TwoStage (LtdfPublicKey Unit Unit) (MessagePair (ZMod 2))
      (LtdfCiphertext (ZMod 2) (ZMod 2)) Bool Unit where
  choose _ := return (⟨0, 1⟩, ())
  guess _ ct := return decide (-ct.image + ct.masked = 1)

/-- Negative attacks 1a and 1b (non-lossy TDF breaks both `ltdfPKE` IND-CPA and `ltdfCommitment`
hiding with advantage `1`): the identity hash is two-universal and key-indistinguishability
advantage is `0`, yet omitting lossiness yields advantage `1` on both schemes. -/
private example :
    let uX : ProbComp (ZMod 2) := $ᵗ (ZMod 2)
    IsTwoUniversal (ProbComp.eval (pure ())) (fun (_ : Unit) (x : ZMod 2) => x) ∧
      Experiment.advantage
        (nonLossyLtdf.keyIndExperimentInj
          (ltdfIndCpaReduction nonLossyLtdf (pure ()) (fun _ x => x) uX nonLossyIndCpaAdversary))
        (nonLossyLtdf.keyIndExperimentLossy
          (ltdfIndCpaReduction nonLossyLtdf (pure ()) (fun _ x => x) uX nonLossyIndCpaAdversary)) =
        0 ∧
      Experiment.advantage
        ((ltdfPKE nonLossyLtdf (pure ()) (fun _ x => x) uX).cpaExperiment
          (fun _ _ _ => true) nonLossyIndCpaAdversary false)
        ((ltdfPKE nonLossyLtdf (pure ()) (fun _ x => x) uX).cpaExperiment
          (fun _ _ _ => true) nonLossyIndCpaAdversary true) = 1 ∧
      Experiment.advantage
        ((ltdfCommitment nonLossyLtdf (pure ()) (fun _ x => x) uX).hidingExperiment
          nonLossyIndCpaAdversary false)
        ((ltdfCommitment nonLossyLtdf (pure ()) (fun _ x => x) uX).hidingExperiment
          nonLossyIndCpaAdversary true) = 1 := by
  intro uX
  have hhash : IsTwoUniversal (ProbComp.eval (pure ())) (fun (_ : Unit) (x : ZMod 2) => x) := by
    intro x y hxy
    have hempty : {i : Unit | x = y} = ∅ := by
      ext _
      simp [hxy]
    simp [hempty]
  have hkey :
      Experiment.advantage
        (nonLossyLtdf.keyIndExperimentInj
          (ltdfIndCpaReduction nonLossyLtdf (pure ()) (fun _ x => x) uX nonLossyIndCpaAdversary))
        (nonLossyLtdf.keyIndExperimentLossy
          (ltdfIndCpaReduction nonLossyLtdf (pure ()) (fun _ x => x) uX nonLossyIndCpaAdversary)) =
        0 := by
    have heq :
        ProbComp.eval (nonLossyLtdf.keyIndExperimentInj
            (ltdfIndCpaReduction nonLossyLtdf (pure ()) (fun _ x => x) uX
              nonLossyIndCpaAdversary)) =
          ProbComp.eval (nonLossyLtdf.keyIndExperimentLossy
            (ltdfIndCpaReduction nonLossyLtdf (pure ()) (fun _ x => x) uX
              nonLossyIndCpaAdversary)) := by
      simp only [LossyTrapdoorFunction.keyIndExperimentInj,
        LossyTrapdoorFunction.keyIndExperimentLossy, nonLossyLtdf, pmf_norm]
    rw [Experiment.advantage, heq, Game.advantage_self]
  have hfalse :
      ProbComp.eval ((ltdfPKE nonLossyLtdf (pure ()) (fun _ x => x) uX).cpaExperiment
          (fun _ _ _ => true) nonLossyIndCpaAdversary false) = PMF.pure false := by
    simp only [uX, PKE.cpaExperiment, ltdfPKE, nonLossyLtdf, nonLossyIndCpaAdversary,
      eval_lrExperiment, ProbComp.eval_uniform, pmf_norm, ↓reduceIte, MessagePair.select_false,
      add_zero, neg_add_cancel]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rfl
  have htrue :
      ProbComp.eval ((ltdfPKE nonLossyLtdf (pure ()) (fun _ x => x) uX).cpaExperiment
          (fun _ _ _ => true) nonLossyIndCpaAdversary true) = PMF.pure true := by
    simp only [uX, PKE.cpaExperiment, ltdfPKE, nonLossyLtdf, nonLossyIndCpaAdversary,
      eval_lrExperiment, ProbComp.eval_uniform, pmf_norm, ↓reduceIte, MessagePair.select_true]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    fin_cases x <;> rfl
  have hcomm_eq (bit : Bool) :
      ProbComp.eval ((ltdfCommitment nonLossyLtdf (pure ()) (fun _ x => x) uX).hidingExperiment
          nonLossyIndCpaAdversary bit) =
        ProbComp.eval ((ltdfPKE nonLossyLtdf (pure ()) (fun _ x => x) uX).cpaExperiment
          (fun _ _ _ => true) nonLossyIndCpaAdversary bit) := by
    simp only [Commitment.Scheme.hidingExperiment, Commitment.Scheme.commitment, ltdfCommitment,
      PKE.cpaExperiment, ltdfPKE, nonLossyLtdf, eval_lrExperiment, pmf_norm, ↓reduceIte]
  have hpke :
      Experiment.advantage
        ((ltdfPKE nonLossyLtdf (pure ()) (fun _ x => x) uX).cpaExperiment
          (fun _ _ _ => true) nonLossyIndCpaAdversary false)
        ((ltdfPKE nonLossyLtdf (pure ()) (fun _ x => x) uX).cpaExperiment
          (fun _ _ _ => true) nonLossyIndCpaAdversary true) = 1 := by
    rw [Experiment.advantage, hfalse, htrue, Game.advantage_pure_false_left]
    simp [Game.succProbability]
  exact ⟨hhash, hkey, hpke, by simpa only [Experiment.advantage, hcomm_eq] using hpke⟩

/-- A 1-bit LTDF whose lossy branch collapses `ZMod 2` to `0`, witnessing that a constant
(non-injective) key breaks both PKE decryption correctness and commitment binding. -/
private def constLossyLtdf : LossyTrapdoorFunction Bool Unit (ZMod 2) (ZMod 2) where
  sampleInj := pure (true, ())
  sampleLossy := pure false
  eval pk x := if pk then x else 0
  invert _ y := y
  lossyImageBound := 1
  invert_eval keys hkeys x := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rfl
  card_image_lossy pk hpk := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    decide

/-- Negative attack 2a (non-injective evaluation breaks `ltdfPKE` decryption correctness): under
the non-injective key `false` of `constLossyLtdf` with the identity hash, decrypting a fresh
encryption of `m : ZMod 2` fails with exact probability `1 / 2`. -/
private example (m : ZMod 2) :
    let uX : ProbComp (ZMod 2) := $ᵗ (ZMod 2)
    Pr[(ProbComp.eval
        ((ltdfPKE constLossyLtdf (pure ()) (fun _ x => x) uX).encrypt ⟨false, ()⟩ m)).map
      fun ct => decide ((ltdfPKE constLossyLtdf (pure ()) (fun _ x => x) uX).decrypt ⟨(), ()⟩ ct ≠
        some m)] = 1 / 2 := by
  intro uX
  have hmap :
      ((ProbComp.eval
            ((ltdfPKE constLossyLtdf (pure ()) (fun _ x => x) uX).encrypt ⟨false, ()⟩ m)).map
          fun ct => decide ((ltdfPKE constLossyLtdf (pure ()) (fun _ x => x) uX).decrypt ⟨(), ()⟩
            ct ≠ some m)) =
        (PMF.uniformOfFintype (ZMod 2)).map fun x : ZMod 2 =>
          decide (-(0 : ZMod 2) + (x + m) ≠ m) := by
    simp only [uX, ltdfPKE, constLossyLtdf, ProbComp.eval_uniform, pmf_norm, Bool.false_eq_true,
      ↓reduceIte, ne_eq, Option.some.injEq]
    rfl
  rw [hmap, Probability.PMF.toReal_uniformOfFintype_map_apply_true]
  have hcard :
      (Finset.univ.filter fun x : ZMod 2 => decide (-(0 : ZMod 2) + (x + m) ≠ m) = true).card =
        1 := by
    fin_cases m <;> decide
  rw [Finset.dens_eq_card_div_card, hcard, ZMod.card]
  norm_num

/-- Negative attack 2b (non-injective key breaks `ltdfCommitment` binding with probability `1`):
under `constLossyLtdf.eval false = fun _ => 0` with identity hash, the commitment `⟨0, 0⟩` opens to
both `(m₀ = 0, x₀ = 0)` and `(m₁ = 1, x₁ = 1)`, giving `Experiment.succProbability = 1` and
sharpness of `ltdfCommitment_bindingExperiment_succProbability_eq` (`1 = 1`). -/
private example :
    let uX : ProbComp (ZMod 2) := $ᵗ (ZMod 2)
    let B : LtdfPublicKey Bool Unit →
        ProbComp (Commitment.BindingCollision (ZMod 2)
          (LtdfCiphertext (ZMod 2) (ZMod 2)) (ZMod 2)) :=
      fun _ => pure ⟨⟨0, 0⟩, 0, 0, 1, 1⟩
    Experiment.succProbability
        ((ltdfCommitment constLossyLtdf (pure ()) (fun _ x => x) uX).bindingExperiment B) = 1 ∧
      Experiment.advantage
        (constLossyLtdf.keyIndExperimentInj
          (ltdfBindingReduction constLossyLtdf (pure ()) (fun _ x => x) B))
        (constLossyLtdf.keyIndExperimentLossy
          (ltdfBindingReduction constLossyLtdf (pure ()) (fun _ x => x) B)) = 1 := by
  intro uX B
  have hgame :
      ProbComp.eval
          ((ltdfCommitment constLossyLtdf (pure ()) (fun _ x => x) uX).bindingExperiment B) =
        PMF.pure true := by
    simp only [B, Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
      ltdfCommitment, constLossyLtdf, pmf_norm]
    rfl
  have hsucc :
      Experiment.succProbability
          ((ltdfCommitment constLossyLtdf (pure ()) (fun _ x => x) uX).bindingExperiment B) = 1 :=
    by
    rw [Experiment.succProbability, hgame]
    simp [Game.succProbability]
  exact ⟨hsucc, (ltdfCommitment_bindingExperiment_succProbability_eq constLossyLtdf (pure ())
    (fun _ x => x) uX B).symm.trans hsucc⟩

/-- Exact two-fair-coin sampler for any 4-element type via an equivalence `Bool × Bool ≃ α`,
witnessing `IsPPTOn encUnit enc (fun _ => $ᵗ α)` on power-of-two cardinalities. -/
private theorem isPPTOn_uniform_of_equiv_bool_prod {α : Type} [Fintype α] [Nonempty α]
    (e : Bool × Bool ≃ α) (enc : α ↪ List Bool) :
    IsPPTOn encUnit enc (fun _ => $ᵗ α) := by
  have htwo : IsPPTOn encUnit enc (fun _ : Unit => do
      let b₀ ← $ᵗ Bool
      let b₁ ← $ᵗ Bool
      return e (b₀, b₁)) := by
    have _ := isPPTOn_uniform_bool encUnit
    have _ := isPPTOn_uniform_bool (encProd encUnit encBool)
    have _ : ComputableInPolyTime (fun p : Bool × Bool => e p) (encProd encBool encBool) enc :=
      ComputableInPolyTime.of_finite _
    realize_ppt
  refine htwo.congr fun _ => ?_
  ext a
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_apply,
    PMF.pure_apply, PMF.uniformOfFintype_apply, tsum_bool]
  have hcard : Fintype.card α = 4 := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr e.symm
  rw [hcard]
  obtain ⟨⟨b₀, b₁⟩, rfl⟩ := e.surjective a
  have hquarter : (2 : ENNReal)⁻¹ * (2 : ENNReal)⁻¹ = (4 : ENNReal)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  cases b₀ <;> cases b₁ <;>
    simp only [e.injective.eq_iff, Prod.mk.injEq, and_self, Bool.true_eq_false,
      Bool.false_eq_true, and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero,
      zero_add, Fintype.card_bool, Nat.cast_ofNat, hquarter]

/-- Positive power-of-two `IsPPTOn` witness: on `toyLtdf` (`|X| = 4`) and `toyLossyId`
(`|Ch| = 4`), both `isPPTOn_ltdfIndCpaReduction` and
`LossyIdentification.isPPTOn_impersonationReduction` instantiate with exact `$ᵗ` (`δ = 0`). -/
private example :
    let A : TwoStage (LtdfPublicKey Bool (ZMod 2 × ZMod 2)) (MessagePair (ZMod 2))
        (LtdfCiphertext (ZMod 2 × ZMod 2) (ZMod 2)) Bool Unit :=
      ⟨fun _ => pure (⟨0, 1⟩, ()), fun _ ct => pure (decide (ct.masked = 1))⟩
    let IAdv : TwoStage Bool Unit (Fin 4) (Fin 4) Unit :=
      ⟨fun _ => pure ((), ()), fun _ ch => pure ch⟩
    IsPPTOn encBool encBool
        (ltdfIndCpaReduction toyLtdf ($ᵗ (ZMod 2 × ZMod 2)) toyInnerProdHash ($ᵗ (ZMod 2 × ZMod 2))
          A) ∧
      IsPPTOn encBool encBool (toyLossyId.impersonationReduction ($ᵗ (Fin 4)) IAdv) := by
  intro A IAdv
  let eX : Bool × Bool ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun p => (if p.1 then 1 else 0, if p.2 then 1 else 0)
      invFun := fun x => (decide (x.1 = 1), decide (x.2 = 1))
      left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl }
  let eCh : Bool × Bool ≃ Fin 4 :=
    { toFun := fun p => ⟨p.1.toNat * 2 + p.2.toNat, by cases p.1 <;> cases p.2 <;> decide⟩
      invFun := fun i => (decide (2 ≤ i.val), decide (i.val % 2 = 1))
      left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let encZ2 : ZMod 2 ↪ List Bool :=
    ⟨fun m => encNat m.val, fun _ _ h => (ZMod.val_injective 2) (encNat.injective h)⟩
  let encX : ZMod 2 × ZMod 2 ↪ List Bool := encProd encZ2 encZ2
  let encCh : Fin 4 ↪ List Bool :=
    ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩
  have hX : IsPPTOn encUnit encX (fun _ => $ᵗ (ZMod 2 × ZMod 2)) :=
    isPPTOn_uniform_of_equiv_bool_prod eX encX
  have hCh : IsPPTOn encUnit encCh (fun _ => $ᵗ (Fin 4)) :=
    isPPTOn_uniform_of_equiv_bool_prod eCh encCh
  have hchooseA : IsPPTOn (encLtdfPublicKey encBool encX) (encProd (encMessagePair encZ2) encUnit)
      A.choose := (ComputableInPolyTime.const (MessagePair.mk (0 : ZMod 2) 1, ())).isPPTOn
  have hguessA : IsPPTOn (encProd encUnit (encLtdfCiphertext encX encZ2)) encBool
      (fun p => A.guess p.1 p.2) := by
    realize_ppt [A]
  refine ⟨isPPTOn_ltdfIndCpaReduction hX hX (ComputableInPolyTime.of_finite _)
      (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _) hchooseA hguessA,
    LossyIdentification.isPPTOn_impersonationReduction (encCmt := encUnit) hCh
      (ComputableInPolyTime.const ((), ())).isPPTOn
      (ComputableInPolyTime.snd encUnit encCh).isPPTOn (ComputableInPolyTime.of_finite _)⟩

/-- Underlying Sigma protocol for the odd-modulus `ZMod 3` lossy identification witness. -/
private noncomputable def toyMod3Sigma :
    Protocols.SigmaProtocol Unit Bool Unit (ZMod 3) (ZMod 3) where
  State := Unit
  commit _ _ := PMF.pure ((), ())
  respond _ _ _ ch := ch
  verify pk _ ch resp := if pk then decide (resp = ch) else decide (ch = 0)

/-- Honest completeness on supported real keys for `toyMod3Sigma`. -/
private theorem toyMod3Sigma_complete :
    ∀ keys ∈ (ProbComp.eval (pure ((), true) : ProbComp (Unit × Bool))).support, ∀ ch,
      ∀ tz ∈ (toyMod3Sigma.transcript keys.1 keys.2 ch).support,
        toyMod3Sigma.Accepts keys.2 tz.1 ch tz.2 := by
  intro keys hkeys ch tz htz
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
  subst hkeys
  simp only [Protocols.SigmaProtocol.transcript, toyMod3Sigma, PMF.pure_map, PMF.support_pure,
    Set.mem_singleton_iff] at htz
  subst htz
  simp [Protocols.SigmaProtocol.Accepts, toyMod3Sigma]

/-- Lossy challenge cardinality bound (`≤ 1`) for `toyMod3Sigma`. -/
private theorem toyMod3Sigma_lossyCard :
    ∀ pk ∈ (ProbComp.eval (pure false : ProbComp Bool)).support, ∀ cmt : Unit,
      ∃ S : Finset (ZMod 3), S.card ≤ 1 ∧
        ∀ ch, (∃ resp, toyMod3Sigma.verify pk cmt ch resp = true) → ch ∈ S := by
  intro pk hpk _
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpk
  subst hpk
  refine ⟨{(0 : ZMod 3)}, by rw [Finset.card_singleton], fun ch hch => ?_⟩
  simp only [toyMod3Sigma, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, exists_const] at hch
  exact Finset.mem_singleton.mpr hch

/-- Concrete odd-modulus `LossyIdentification` over `Ch = ZMod 3` with lossy soundness `1 / 3`. -/
private noncomputable def toyMod3LossyId : LossyIdentification Unit Bool Unit (ZMod 3) (ZMod 3) :=
  LossyIdentification.ofCardBound toyMod3Sigma (pure ((), true)) (pure false)
    toyMod3Sigma_complete 1 toyMod3Sigma_lossyCard

/-- Concrete odd-modulus LTDF over `X = Y = ZMod 3`. -/
private def toyMod3Ltdf : LossyTrapdoorFunction Bool Unit (ZMod 3) (ZMod 3) where
  sampleInj := pure (true, ())
  sampleLossy := pure false
  eval pk x := if pk then x else 0
  invert _ y := y
  lossyImageBound := 1
  invert_eval keys hkeys x := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rfl
  card_image_lossy pk hpk := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    decide

/-- Positive odd-modulus approximate-sampler witness on `ZMod 3`: although exact `$ᵗ (ZMod 3)` is
impossible for fair-coin `IsPPTOn`, the bounded modular sampler `sampleModNat 4 3` satisfies
`IsPPTOn`, achieves `CloseTo` distance `3 / 16` from uniform, certifies both
`isPPTOn_ltdfIndCpaReduction` and `LossyIdentification.isPPTOn_impersonationReduction`, and yields
a non-trivial impersonation bound with `lossySoundness + 2 * (3 / 16) = 17 / 24 < 1`. -/
private example :
    let sampleZ3 : ProbComp (ZMod 3) := (Nat.cast : ℕ → ZMod 3) <$> ProbComp.sampleModNat 4 3
    let A : TwoStage (LtdfPublicKey Bool Unit) (MessagePair (ZMod 3))
        (LtdfCiphertext (ZMod 3) (ZMod 3)) Bool Unit :=
      ⟨fun _ => pure (⟨0, 1⟩, ()), fun _ ct => pure (decide (ct.masked = 1))⟩
    let IAdv : TwoStage Bool Unit (ZMod 3) (ZMod 3) Unit :=
      ⟨fun _ => pure ((), ()), fun _ ch => pure ch⟩
    IsPPTOn encBool encBool
        (ltdfIndCpaReduction toyMod3Ltdf (pure ()) (fun _ x => x) sampleZ3 A) ∧
      IsPPTOn encBool encBool (toyMod3LossyId.impersonationReduction sampleZ3 IAdv) ∧
      Experiment.succProbability (toyMod3LossyId.impersonationExperiment IAdv) ≤
        Experiment.advantage
          (toyMod3LossyId.keyIndExperimentReal
            (toyMod3LossyId.impersonationReduction sampleZ3 IAdv))
          (toyMod3LossyId.keyIndExperimentLossy
            (toyMod3LossyId.impersonationReduction sampleZ3 IAdv)) +
        toyMod3LossyId.lossySoundness + 2 * ((3 : ℝ≥0) / 2 ^ 4) ∧
      toyMod3LossyId.lossySoundness + 2 * ((3 : ℝ≥0) / 2 ^ 4) < 1 := by
  intro sampleZ3 A IAdv
  let encZ3 : ZMod 3 ↪ List Bool :=
    ⟨fun x => encNat x.val, fun _ _ h => (ZMod.val_injective 3) (encNat.injective h)⟩
  have hsampleZ3 : IsPPTOn encUnit encZ3 (fun _ => sampleZ3) :=
    (isPPTOn_sampleModNat (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 3)).map
      (computableInPolyTime_natCast_zmod encZ3 ComputableInPolyTime.id')
  have hclose : CloseTo (ProbComp.eval sampleZ3) (PMF.uniformOfFintype (ZMod 3))
      (((3 : ℝ≥0) / 2 ^ 4 : ℝ≥0) : ENNReal) := by
    have h := (closeTo_uniform_sampleModNat 4 3).symm
    simpa only [sampleZ3, ProbComp.eval_map, ENNReal.coe_div (pow_ne_zero 4 two_ne_zero),
      ENNReal.coe_ofNat, ENNReal.coe_pow, Nat.cast_ofNat] using h
  have hchooseA :
      IsPPTOn (encLtdfPublicKey encBool encUnit) (encProd (encMessagePair encZ3) encUnit)
        A.choose := (ComputableInPolyTime.const (MessagePair.mk (0 : ZMod 3) 1, ())).isPPTOn
  have hguessA : IsPPTOn (encProd encUnit (encLtdfCiphertext encZ3 encZ3)) encBool
      (fun p => A.guess p.1 p.2) := by
    realize_ppt [A]
  refine ⟨isPPTOn_ltdfIndCpaReduction (ComputableInPolyTime.const ()).isPPTOn hsampleZ3
      (ComputableInPolyTime.of_finite _) (ComputableInPolyTime.of_finite _)
      (ComputableInPolyTime.of_finite _) hchooseA hguessA,
    LossyIdentification.isPPTOn_impersonationReduction (encCmt := encUnit) hsampleZ3
      (ComputableInPolyTime.const ((), ())).isPPTOn
      (ComputableInPolyTime.snd encUnit encZ3).isPPTOn (ComputableInPolyTime.of_finite _),
    toyMod3LossyId.succProbability_impersonationExperiment_le sampleZ3 hclose IAdv, ?_⟩
  simp only [toyMod3LossyId, LossyIdentification.ofCardBound_lossySoundness, ZMod.card]
  norm_num

/-- Negative witness 3 (dyadic impossibility of exact uniform sampling on odd cardinalities): no
fair-coin strict-PPT machine realizes exact `$ᵗ (ZMod 3)`, explaining why
`isPPTOn_ltdfIndCpaReduction` and `LossyIdentification.isPPTOn_impersonationReduction` take
explicit samplers `sampleX` and `sampleCh` rather than requiring
`IsPPTOn encUnit _ (fun _ => $ᵗ _)`. -/
private example (encZ : ZMod 3 ↪ List Bool) :
    ¬ IsPPTOn encUnit encZ (fun _ => $ᵗ (ZMod 3)) := by
  intro hsample
  let ind : ZMod 3 → List Bool := fun x => if x = 0 then [true] else []
  have hmapped : IsPPTOn encUnit encBits (fun _ => ind <$> ($ᵗ (ZMod 3))) :=
    hsample.map (ComputableInPolyTime.of_finite ind)
  obtain ⟨k, State, _, machine, c, d, hrun⟩ := hmapped.exists_halting_polyClock
  let τ : ℕ := c * ((encUnit ()).length + 1) ^ d
  have heq :
      ((ProbComp.eval (ind <$> ($ᵗ (ZMod 3)))).map encBits) [true] =
        ProbComp.eval (machine.runClosed τ (encUnit ())) [true] :=
    congrArg (fun p : PMF (List Bool) => p [true]) (hrun ()).1
  rw [Turing.MultiTapePTM.eval_runClosed_apply_eq_acceptCount] at heq
  have hlhs : ((ProbComp.eval (ind <$> ($ᵗ (ZMod 3)))).map encBits) [true] = (3 : ENNReal)⁻¹ := by
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp, PMF.map_apply]
    simp only [Function.comp_apply, encBits_apply, ind, tsum_fintype, PMF.uniformOfFintype_apply,
      ZMod.card]
    rw [Finset.sum_eq_single (0 : ZMod 3)]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : ZMod 3)) hmem
  rw [hlhs] at heq
  have hmul : (2 : ENNReal) ^ τ = 3 * (machine.acceptCount (encUnit ()) τ : ENNReal) := by
    have h1 := congrArg (fun z : ENNReal => (3 : ENNReal) * ((2 : ENNReal) ^ τ * z)) heq
    rw [← mul_assoc, mul_comm (3 : ENNReal) ((2 : ENNReal) ^ τ), mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one,
      ENNReal.mul_div_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)] at h1
    exact h1
  have hnat : 2 ^ τ = 3 * machine.acceptCount (encUnit ()) τ := by exact_mod_cast hmul
  have hdvd : 3 ∣ 2 ^ τ := ⟨machine.acceptCount (encUnit ()) τ, hnat⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  cases j with
  | zero => simp at hj
  | succ j' =>
    have h2 : 2 ∣ 3 := by
      rw [hj, pow_succ']
      exact dvd_mul_right 2 (2 ^ j')
    omega

end FiniteWitnesses

end Cslib.Crypto
