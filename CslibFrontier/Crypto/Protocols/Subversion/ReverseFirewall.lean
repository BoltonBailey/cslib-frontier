/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.NormNum

/-!
# Algorithm Substitution Attacks and Cryptographic Reverse Firewalls

This module formalizes **algorithm substitution attacks (ASAs)** against randomized public-key
encryption (adapting the subversion model introduced for symmetric encryption in
[BellarePatersonRogaway2014]) and **cryptographic reverse firewalls (CRFs)** that sanitize outgoing
ciphertexts to defeat subversion (after [MironovStephensDavidowitz2015]).

A randomized encryption scheme (`RandomizedEncScheme`) consists of a key-pair generator, a
randomized encryption algorithm, and a deterministic decryption algorithm. A subverted
implementation (`SubvertedEnc`) takes an auxiliary covert signal `s : S` together with `(pk, m)`
and outputs a ciphertext distribution; it is **functionality-maintaining**
(`FunctionalityMaintaining`) when every ciphertext in its support still decrypts to `m` under the
matching secret key. A **cryptographic reverse firewall** (`ReverseFirewall`) intercepts every
outgoing ciphertext and applies a public sanitization distribution `sanitize pk ct : PMF CT`
without knowing the secret key or plaintext.

## Main definitions

* `Cslib.Crypto.Protocols.Subversion.KeyPair`,
  `Cslib.Crypto.Protocols.Subversion.RandomizedEncScheme`,
  `Cslib.Crypto.Protocols.Subversion.SubvertedEnc`,
  `Cslib.Crypto.Protocols.Subversion.ReverseFirewall`: named domain records for key pairs,
  randomized encryption, subverted implementations, and reverse firewalls.
* `Cslib.Crypto.Protocols.Subversion.RandomizedEncScheme.Correct`,
  `Cslib.Crypto.Protocols.Subversion.FunctionalityMaintaining`,
  `Cslib.Crypto.Protocols.Subversion.SanitizeCorrect`,
  `Cslib.Crypto.Protocols.Subversion.ExactSanitizing`: support-level correctness and exact
  sanitization predicates.
* `Cslib.Crypto.Protocols.Subversion.SubversionDetectGame`,
  `Cslib.Crypto.Protocols.Subversion.KeyExfiltrationGame`,
  `Cslib.Crypto.Protocols.Subversion.LRChallenge`,
  `Cslib.Crypto.Protocols.Subversion.LRAdversary`,
  `Cslib.Crypto.Protocols.Subversion.lrGame`,
  `Cslib.Crypto.Protocols.Subversion.subvertedLRGame`: `Cslib.Crypto.Game`-based subversion
  detection, secret-bit exfiltration, and two-stage left-or-right (LR-CPA) games.
* `Cslib.Crypto.Protocols.Subversion.honestElGamalScheme`,
  `Cslib.Crypto.Protocols.Subversion.elGamalFirewall`,
  `Cslib.Crypto.Protocols.Subversion.elGamalBitLeakASA`,
  `Cslib.Crypto.Protocols.Subversion.elGamalBitExtractor`: ElGamal instantiation reusing
  `Cslib.Crypto.Protocols.ElGamalMixnet.reEncDist`, concrete bit-leaking ASA, and ciphertext
  extractor.

## Main results

* `Cslib.Crypto.Protocols.Subversion.functionalityMaintaining_wrapSub`: every decryption-preserving
  reverse firewall maintains functionality of every functionality-maintaining subversion.
* `Cslib.Crypto.Protocols.Subversion.exactSanitizing_subversionDetect_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.Subversion.exactSanitizing_keyExfiltration_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.Subversion.exactSanitizing_bitRecovery_eq_half`: an exact sanitizing
  firewall achieves `Game.advantage = 0` in both subversion detection and key/bit exfiltration (and
  exact guessing probability `1 / 2`) against every unbounded distinguisher, even one knowing `sk`.
* `Cslib.Crypto.Protocols.Subversion.exactSanitizing_preserves_lr_indistinguishable`,
  `Cslib.Crypto.Protocols.Subversion.exactSanitizing_preserves_lr_indistinguishableWithError`:
  exact zero-loss LR-CPA preservation across functionality-maintaining subversions.
* `Cslib.Crypto.Protocols.Subversion.elGamalFirewall_exactSanitizing`,
  `Cslib.Crypto.Protocols.Subversion.elGamalFirewall_primeOrder_exactSanitizing`,
  `Cslib.Crypto.Protocols.Subversion.elGamalFirewall_keyExfiltration_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.Subversion.elGamalFirewall_lr_indistinguishable_iff`: ElGamal
  re-randomization via `ElGamalMixnet.reEncDist` is an exact-sanitizing reverse firewall achieving
  zero exfiltration advantage and exact LR-CPA security equivalence against every
  functionality-maintaining subversion whenever `c ↦ c • g` is surjective (in particular, in every
  prime-order group with `g ≠ 0`).
* `Cslib.Crypto.Protocols.Subversion.elGamalBitLeakASA_functionalityMaintaining`,
  `Cslib.Crypto.Protocols.Subversion.elGamalBitLeakASA_exfiltration_advantage_eq_one`,
  `Cslib.Crypto.Protocols.Subversion.elGamalBitLeakASA_bitRecovery_eq_one`: self-contained
  public-key functionality-maintaining ElGamal randomness-subversion instantiation achieving exact
  exfiltration advantage `1` and bit recovery probability `1` without a firewall.

## Scope

All subversion-resistance and sanitization-collapse theorems in this module are exact and
information-theoretic (`PMF`-level, holding against computationally unbounded distinguishers and
subverters, even when the distinguisher sees the secret key). Security preservation transfers any
`Game.Indistinguishable` or `Game.IndistinguishableWithError` LR-CPA guarantee (including for any
admitted efficient adversary predicate) from the honest scheme to the firewalled subverted scheme.
Stateful multi-message ASAs, symmetric-key AEAD surveillance models, interactive multi-round
protocol firewalls from [BellarePatersonRogaway2014] and [MironovStephensDavidowitz2015], and
independent primary-source verification remain open under #18400.

## References

* [M. Bellare, K. G. Paterson, P. Rogaway, *Security of Symmetric Encryption against Mass
  Surveillance*][BellarePatersonRogaway2014].
* [I. Mironov, N. Stephens-Davidowitz, *Cryptographic Reverse
  Firewalls*][MironovStephensDavidowitz2015].
-/

public section

namespace Cslib.Crypto.Protocols.Subversion

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Domain records for schemes, subversions, and reverse firewalls -/

/-- A public/secret key pair. -/
@[ext]
structure KeyPair (PK SK : Type*) where
  /-- Public encryption key. -/
  pk : PK
  /-- Secret decryption key. -/
  sk : SK

/-- A randomized public-key encryption scheme over key spaces `(PK, SK)`, message space `M`, and
ciphertext space `CT`. -/
structure RandomizedEncScheme (PK SK M CT : Type*) where
  /-- Key-pair generation distribution. -/
  keyGen : PMF (KeyPair PK SK)
  /-- Honest randomized encryption algorithm. -/
  enc : PK → M → PMF CT
  /-- Deterministic decryption algorithm. -/
  dec : SK → CT → M

/-- A subverted encryption implementation parameterized by an auxiliary covert signal or trigger
`s : S` (e.g., a hidden bit or secret held by the subverter). -/
structure SubvertedEnc (PK M CT S : Type*) where
  /-- Subverted randomized encryption algorithm taking signal `s`, public key `pk`, and `m`. -/
  enc : S → PK → M → PMF CT

/-- A cryptographic reverse firewall wrapping outgoing ciphertexts via a public randomized
sanitization kernel `sanitize pk ct : PMF CT`. -/
structure ReverseFirewall (PK CT : Type*) where
  /-- Public ciphertext sanitization distribution depending only on `pk` and `ct`. -/
  sanitize : PK → CT → PMF CT

namespace RandomizedEncScheme

variable {PK SK M CT S : Type*}

/-- Perfect support-level decryption correctness of a randomized encryption scheme: every ciphertext
in the support of `scheme.enc kp.pk m` decrypts to `m` under `kp.sk`. -/
@[expose] def Correct (scheme : RandomizedEncScheme PK SK M CT) : Prop :=
  ∀ kp ∈ scheme.keyGen.support, ∀ m ct, ct ∈ (scheme.enc kp.pk m).support → scheme.dec kp.sk ct = m

/-- Embed an honest encryption scheme as a subverted implementation that ignores the signal `s`. -/
@[expose] def toSubverted (scheme : RandomizedEncScheme PK SK M CT) (S : Type*) :
    SubvertedEnc PK M CT S where
  enc _ pk m := scheme.enc pk m

/-- Applying `toSubverted` ignores the covert signal `s`. -/
@[simp, scoped grind =]
theorem toSubverted_enc (scheme : RandomizedEncScheme PK SK M CT) (S : Type*)
    (s : S) (pk : PK) (m : M) :
    (scheme.toSubverted S).enc s pk m = scheme.enc pk m := rfl

end RandomizedEncScheme

/-- A subverted encryption implementation is **functionality-maintaining** for `scheme` if, for
every covert signal `s`, every key pair `kp` in the support of `scheme.keyGen`, every plaintext `m`,
and every ciphertext `ct` in the support of `sub.enc s kp.pk m`, decrypting `ct` under `kp.sk`
recovers `m`. -/
@[expose] def FunctionalityMaintaining {PK SK M CT S : Type*}
    (scheme : RandomizedEncScheme PK SK M CT) (sub : SubvertedEnc PK M CT S) : Prop :=
  ∀ (s : S) (kp : KeyPair PK SK), kp ∈ scheme.keyGen.support →
    ∀ (m : M) (ct : CT), ct ∈ (sub.enc s kp.pk m).support → scheme.dec kp.sk ct = m

/-- Any correct honest scheme is functionality-maintaining when viewed as a subverted
implementation ignoring `s`. -/
theorem functionalityMaintaining_toSubverted {PK SK M CT S : Type*}
    {scheme : RandomizedEncScheme PK SK M CT} (hcorr : scheme.Correct) :
    FunctionalityMaintaining scheme (scheme.toSubverted S) :=
  fun _ kp hkp m ct hct => hcorr kp hkp m ct hct

/-- Support-level functionality maintenance is equivalent to decrypting correctly with real
probability `1` for every signal, generated key pair, and plaintext. -/
theorem functionalityMaintaining_iff_prob_eq_one {PK SK M CT S : Type*} [DecidableEq M]
    (scheme : RandomizedEncScheme PK SK M CT) (sub : SubvertedEnc PK M CT S) :
    FunctionalityMaintaining scheme sub ↔
      ∀ (s : S) (kp : KeyPair PK SK), kp ∈ scheme.keyGen.support → ∀ m : M,
        Pr[(sub.enc s kp.pk m).map (fun ct => decide (scheme.dec kp.sk ct = m))] = 1 := by
  constructor
  · intro hfm s kp hkp m
    have hpure : (sub.enc s kp.pk m).map (fun ct => decide (scheme.dec kp.sk ct = m)) =
        PMF.pure true :=
      Probability.PMF.map_eq_pure_iff.mpr fun ct hct => by
        simp [hfm s kp hkp m ct hct]
    rw [hpure]
    simp
  · intro hprob s kp hkp m ct hct
    have hsucc : Game.succProbability
        ((sub.enc s kp.pk m).map (fun c => decide (scheme.dec kp.sk c = m))) = 1 :=
      NNReal.coe_inj.mp (by simpa [Game.coe_succProbability] using hprob s kp hkp m)
    have hpure := Game.succProbability_eq_one_iff.mp hsucc
    have hdec := Probability.PMF.map_eq_pure_iff.mp hpure ct hct
    exact of_decide_eq_true hdec

namespace ReverseFirewall

variable {PK SK M CT S : Type*}

/-- The identity (passthrough) reverse firewall that forwards every ciphertext unchanged. -/
@[expose] noncomputable def id (PK CT : Type*) : ReverseFirewall PK CT where
  sanitize _ ct := PMF.pure ct

/-- The identity firewall maps every ciphertext to its point mass. -/
@[simp, scoped grind =]
theorem id_sanitize (pk : PK) (ct : CT) :
    (ReverseFirewall.id PK CT).sanitize pk ct = PMF.pure ct := rfl

/-- Compose a reverse firewall `W` after a subverted encryption implementation `sub`. -/
@[expose] noncomputable def wrapSub (W : ReverseFirewall PK CT) (sub : SubvertedEnc PK M CT S) :
    SubvertedEnc PK M CT S where
  enc s pk m := (sub.enc s pk m).bind (W.sanitize pk)

/-- Ciphertext distribution of a firewalled subverted implementation. -/
@[simp, scoped grind =]
theorem wrapSub_enc (W : ReverseFirewall PK CT) (sub : SubvertedEnc PK M CT S)
    (s : S) (pk : PK) (m : M) :
    (W.wrapSub sub).enc s pk m = (sub.enc s pk m).bind (W.sanitize pk) := rfl

/-- Wrapping a subverted implementation with the identity firewall leaves it unchanged. -/
@[simp, scoped grind =]
theorem id_wrapSub (sub : SubvertedEnc PK M CT S) :
    (ReverseFirewall.id PK CT).wrapSub sub = sub := by
  cases sub
  simp only [wrapSub, id, PMF.bind_pure]

/-- Compose a reverse firewall `W` after an honest encryption scheme `scheme`. -/
@[expose] noncomputable def wrapScheme (W : ReverseFirewall PK CT)
    (scheme : RandomizedEncScheme PK SK M CT) : RandomizedEncScheme PK SK M CT where
  keyGen := scheme.keyGen
  enc pk m := (scheme.enc pk m).bind (W.sanitize pk)
  dec := scheme.dec

/-- Key generation is unchanged by wrapping a scheme with a reverse firewall. -/
@[simp, scoped grind =]
theorem wrapScheme_keyGen (W : ReverseFirewall PK CT) (scheme : RandomizedEncScheme PK SK M CT) :
    (W.wrapScheme scheme).keyGen = scheme.keyGen := rfl

/-- Encryption distribution of a firewalled honest scheme. -/
@[simp, scoped grind =]
theorem wrapScheme_enc (W : ReverseFirewall PK CT) (scheme : RandomizedEncScheme PK SK M CT)
    (pk : PK) (m : M) :
    (W.wrapScheme scheme).enc pk m = (scheme.enc pk m).bind (W.sanitize pk) := rfl

/-- Decryption is unchanged by wrapping a scheme with a reverse firewall. -/
@[simp, scoped grind =]
theorem wrapScheme_dec (W : ReverseFirewall PK CT) (scheme : RandomizedEncScheme PK SK M CT) :
    (W.wrapScheme scheme).dec = scheme.dec := rfl

/-- Wrapping a scheme with the identity firewall leaves it unchanged. -/
@[simp, scoped grind =]
theorem id_wrapScheme (scheme : RandomizedEncScheme PK SK M CT) :
    (ReverseFirewall.id PK CT).wrapScheme scheme = scheme := by
  cases scheme
  simp only [wrapScheme, id, PMF.bind_pure]

end ReverseFirewall

/-- A reverse firewall `W` preserves decryption for `scheme` if every sanitized ciphertext `ct'` in
the support of `W.sanitize kp.pk ct` decrypts to the same plaintext as `ct`. -/
@[expose] def SanitizeCorrect {PK SK M CT : Type*}
    (scheme : RandomizedEncScheme PK SK M CT) (W : ReverseFirewall PK CT) : Prop :=
  ∀ kp ∈ scheme.keyGen.support, ∀ ct ct',
    ct' ∈ (W.sanitize kp.pk ct).support → scheme.dec kp.sk ct' = scheme.dec kp.sk ct

/-- **CRF functionality maintenance**: a decryption-preserving reverse firewall preserves
functionality of every functionality-maintaining subverted implementation. -/
theorem functionalityMaintaining_wrapSub {PK SK M CT S : Type*}
    {scheme : RandomizedEncScheme PK SK M CT} {W : ReverseFirewall PK CT}
    {sub : SubvertedEnc PK M CT S}
    (hW : SanitizeCorrect scheme W) (hfm : FunctionalityMaintaining scheme sub) :
    FunctionalityMaintaining scheme (W.wrapSub sub) := by
  intro s kp hkp m ct' hct'
  rw [ReverseFirewall.wrapSub_enc, PMF.mem_support_bind_iff] at hct'
  obtain ⟨ct, hct, hct'⟩ := hct'
  rw [hW kp hkp ct ct' hct', hfm s kp hkp m ct hct]

/-- A decryption-preserving reverse firewall preserves correctness of the honest scheme. -/
theorem correct_wrapScheme {PK SK M CT : Type*}
    {scheme : RandomizedEncScheme PK SK M CT} {W : ReverseFirewall PK CT}
    (hW : SanitizeCorrect scheme W) (hcorr : scheme.Correct) :
    (W.wrapScheme scheme).Correct := by
  intro kp hkp m ct' hct'
  rw [ReverseFirewall.wrapScheme_enc, PMF.mem_support_bind_iff] at hct'
  obtain ⟨ct, hct, hct'⟩ := hct'
  rw [ReverseFirewall.wrapScheme_dec, hW kp hkp ct ct' hct', hcorr kp hkp m ct hct]

/-! ### Canonical security games: subversion detection, secret exfiltration, and LR-CPA -/

/-- A subversion-detection game configuration comparing an honest encryption scheme `scheme` against
a subverted implementation `sub` on auxiliary signal `secret` and plaintext `msg`. -/
structure SubversionDetectGame (PK SK M CT S : Type*) where
  /-- Underlying honest randomized encryption scheme. -/
  scheme : RandomizedEncScheme PK SK M CT
  /-- Candidate subverted encryption implementation. -/
  sub : SubvertedEnc PK M CT S
  /-- Covert signal / trigger supplied to `sub`. -/
  secret : S
  /-- Challenge plaintext. -/
  msg : M

namespace SubversionDetectGame

variable {PK SK M CT S : Type*}

/-- Honest-world experiment: sample `kp ← scheme.keyGen`, encrypt `msg` honestly, and run `D kp`. -/
@[expose] noncomputable def honestRun (g : SubversionDetectGame PK SK M CT S)
    (D : KeyPair PK SK → CT → Game) : Game :=
  g.scheme.keyGen.bind fun kp => (g.scheme.enc kp.pk g.msg).bind (D kp)

/-- Subverted-world experiment: sample `kp ← scheme.keyGen`, encrypt `msg` via `sub`, and run
`D kp`. -/
@[expose] noncomputable def subvertedRun (g : SubversionDetectGame PK SK M CT S)
    (D : KeyPair PK SK → CT → Game) : Game :=
  g.scheme.keyGen.bind fun kp => (g.sub.enc g.secret kp.pk g.msg).bind (D kp)

/-- Apply a reverse firewall `W` to both the honest and subverted sides of the detection game. -/
@[expose] noncomputable def withFirewall (g : SubversionDetectGame PK SK M CT S)
    (W : ReverseFirewall PK CT) : SubversionDetectGame PK SK M CT S where
  scheme := W.wrapScheme g.scheme
  sub := W.wrapSub g.sub
  secret := g.secret
  msg := g.msg

/-- Applying the identity firewall leaves `SubversionDetectGame` unchanged. -/
@[simp, scoped grind =]
theorem withFirewall_id (g : SubversionDetectGame PK SK M CT S) :
    g.withFirewall (ReverseFirewall.id PK CT) = g := by
  cases g
  simp only [withFirewall, ReverseFirewall.id_wrapScheme, ReverseFirewall.id_wrapSub]

end SubversionDetectGame

/-- A secret/bit exfiltration game configuration in which a subverted implementation attempts to
communicate one of two hidden signals `secret₀` or `secret₁` through an encryption of `msg`. -/
structure KeyExfiltrationGame (PK SK M CT S : Type*) where
  /-- Underlying honest randomized encryption scheme. -/
  scheme : RandomizedEncScheme PK SK M CT
  /-- Subverted encryption implementation attempting to leak the covert signal. -/
  sub : SubvertedEnc PK M CT S
  /-- Covert signal embedded when the challenge bit is `false`. -/
  secret₀ : S
  /-- Covert signal embedded when the challenge bit is `true`. -/
  secret₁ : S
  /-- Challenge plaintext encrypted under `sub`. -/
  msg : M

namespace KeyExfiltrationGame

variable {PK SK M CT S : Type*}

/-- Challenge experiment for bit `b`: sample `kp ← scheme.keyGen`, run `sub` on `secret₀`/`secret₁`,
and pass `(kp, ct)` to the Big-Brother distinguisher `D` (giving `D` full key knowledge makes
exfiltration-resistance strictly stronger). -/
@[expose] noncomputable def run (g : KeyExfiltrationGame PK SK M CT S) (b : Bool)
    (D : KeyPair PK SK → CT → Game) : Game :=
  g.scheme.keyGen.bind fun kp =>
    (g.sub.enc (bif b then g.secret₁ else g.secret₀) kp.pk g.msg).bind (D kp)

/-- Uniform hidden-bit recovery experiment: sample a uniform bit `b : Bool`, run `g.run b D`, and
output whether `D`'s guess equals `b`. -/
@[expose] noncomputable def bitRecoveryGame (g : KeyExfiltrationGame PK SK M CT S)
    (D : KeyPair PK SK → CT → Game) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b => (g.run b D).map fun guess => guess == b

/-- Wrap the scheme and subverted implementation in `g` with reverse firewall `W`. -/
@[expose] noncomputable def withFirewall (g : KeyExfiltrationGame PK SK M CT S)
    (W : ReverseFirewall PK CT) : KeyExfiltrationGame PK SK M CT S where
  scheme := W.wrapScheme g.scheme
  sub := W.wrapSub g.sub
  secret₀ := g.secret₀
  secret₁ := g.secret₁
  msg := g.msg

/-- Applying the identity firewall leaves `KeyExfiltrationGame` unchanged. -/
@[simp, scoped grind =]
theorem withFirewall_id (g : KeyExfiltrationGame PK SK M CT S) :
    g.withFirewall (ReverseFirewall.id PK CT) = g := by
  cases g
  simp only [withFirewall, ReverseFirewall.id_wrapScheme, ReverseFirewall.id_wrapSub]

end KeyExfiltrationGame

/-- Challenge message pair and saved adversary state returned by stage 1 of an LR-CPA adversary. -/
structure LRChallenge (M : Type) (σ : Type*) where
  /-- Pair of equal-status challenge messages chosen by the adversary. -/
  pair : MessagePair M
  /-- State passed to the guessing stage. -/
  state : σ

/-- Two-stage left-or-right (LR-CPA) adversary operating on `PMF` distributions. -/
structure LRAdversary (PK : Type*) (M : Type) (CT σ : Type*) where
  /-- Stage 1: given `pk`, output a challenge message pair and saved state. -/
  choose : PK → PMF (LRChallenge M σ)
  /-- Stage 2: given saved state and challenge ciphertext, output a distinguishing bit. -/
  guess : σ → CT → Game

/-- Honest two-stage left-or-right (LR-CPA) game for `scheme` on challenge bit `b`. -/
@[expose] noncomputable def lrGame {PK SK CT σ : Type*} {M : Type}
    (scheme : RandomizedEncScheme PK SK M CT) (A : LRAdversary PK M CT σ) (b : Bool) : Game :=
  scheme.keyGen.bind fun kp =>
    (A.choose kp.pk).bind fun ch =>
      (scheme.enc kp.pk (ch.pair.select b)).bind (A.guess ch.state)

/-- Subverted two-stage left-or-right (LR-CPA) game replacing `scheme.enc` with `sub.enc s`. -/
@[expose] noncomputable def subvertedLRGame {PK SK CT S σ : Type*} {M : Type}
    (scheme : RandomizedEncScheme PK SK M CT) (sub : SubvertedEnc PK M CT S) (s : S)
    (A : LRAdversary PK M CT σ) (b : Bool) : Game :=
  scheme.keyGen.bind fun kp =>
    (A.choose kp.pk).bind fun ch =>
      (sub.enc s kp.pk (ch.pair.select b)).bind (A.guess ch.state)

/-! ### Generic reverse-firewall theorems -/

/-- A reverse firewall `W` is **exact-sanitizing** for `scheme` if sanitizing any ciphertext `ct`
decrypting to `m` under `kp.sk` produces the exact honest encryption distribution
`scheme.enc kp.pk m`. -/
@[expose] def ExactSanitizing {PK SK M CT : Type*}
    (scheme : RandomizedEncScheme PK SK M CT) (W : ReverseFirewall PK CT) : Prop :=
  ∀ kp ∈ scheme.keyGen.support, ∀ m ct,
    scheme.dec kp.sk ct = m → W.sanitize kp.pk ct = scheme.enc kp.pk m

/-- **Sanitization collapse**: under an exact-sanitizing firewall, every functionality-maintaining
subverted implementation has the exact same output ciphertext distribution as the honest scheme. -/
theorem exactSanitizing_wrapSub_enc {PK SK M CT S : Type*}
    {scheme : RandomizedEncScheme PK SK M CT} {W : ReverseFirewall PK CT}
    {sub : SubvertedEnc PK M CT S}
    (hW : ExactSanitizing scheme W) (hfm : FunctionalityMaintaining scheme sub)
    (s : S) {kp : KeyPair PK SK} (hkp : kp ∈ scheme.keyGen.support) (m : M) :
    (W.wrapSub sub).enc s kp.pk m = scheme.enc kp.pk m := by
  rw [ReverseFirewall.wrapSub_enc]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => scheme.enc kp.pk m) ?_).trans
    (PMF.bind_const _ _)
  intro ct hct
  exact hW kp hkp m ct (hfm s kp hkp m ct hct)

/-- Under an exact-sanitizing firewall, wrapping a correct honest scheme preserves its encryption
distribution identically on all supported keys. -/
theorem exactSanitizing_wrapScheme_enc {PK SK M CT : Type*}
    {scheme : RandomizedEncScheme PK SK M CT} {W : ReverseFirewall PK CT}
    (hW : ExactSanitizing scheme W) (hcorr : scheme.Correct)
    {kp : KeyPair PK SK} (hkp : kp ∈ scheme.keyGen.support) (m : M) :
    (W.wrapScheme scheme).enc kp.pk m = scheme.enc kp.pk m := by
  rw [ReverseFirewall.wrapScheme_enc]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => scheme.enc kp.pk m) ?_).trans
    (PMF.bind_const _ _)
  intro ct hct
  exact hW kp hkp m ct (hcorr kp hkp m ct hct)

/-- **Zero subversion-detection advantage**: an exact-sanitizing firewall makes every
functionality-maintaining subverted implementation identically distributed to the firewalled
honest scheme (`Game.advantage = 0`), even against an unbounded distinguisher knowing `sk`. -/
theorem exactSanitizing_subversionDetect_advantage_eq_zero {PK SK M CT S : Type*}
    {g : SubversionDetectGame PK SK M CT S} {W : ReverseFirewall PK CT}
    (hW : ExactSanitizing g.scheme W) (hcorr : g.scheme.Correct)
    (hfm : FunctionalityMaintaining g.scheme g.sub) (D : KeyPair PK SK → CT → Game) :
    Game.advantage ((g.withFirewall W).honestRun D) ((g.withFirewall W).subvertedRun D) = 0 := by
  have heq : (g.withFirewall W).honestRun D = (g.withFirewall W).subvertedRun D := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
    rw [SubversionDetectGame.withFirewall] at hkp ⊢
    rw [ReverseFirewall.wrapScheme_keyGen] at hkp
    dsimp only
    rw [exactSanitizing_wrapScheme_enc hW hcorr hkp g.msg,
      exactSanitizing_wrapSub_enc hW hfm g.secret hkp g.msg]
  rw [heq, Game.advantage_self]

/-- Under an exact-sanitizing firewall, `KeyExfiltrationGame.run` collapses to the honest
encryption distribution independently of the challenge bit `b`. -/
private lemma exactSanitizing_keyExfiltration_run_eq {PK SK M CT S : Type*}
    {g : KeyExfiltrationGame PK SK M CT S} {W : ReverseFirewall PK CT}
    (hW : ExactSanitizing g.scheme W) (hfm : FunctionalityMaintaining g.scheme g.sub)
    (D : KeyPair PK SK → CT → Game) (b : Bool) :
    (g.withFirewall W).run b D =
      g.scheme.keyGen.bind fun kp => (g.scheme.enc kp.pk g.msg).bind (D kp) := by
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
  rw [KeyExfiltrationGame.withFirewall, ReverseFirewall.wrapScheme_keyGen] at hkp
  dsimp only [KeyExfiltrationGame.withFirewall]
  exact congrArg (·.bind (D kp))
    (exactSanitizing_wrapSub_enc hW hfm (bif b then g.secret₁ else g.secret₀) hkp g.msg)

/-- **Strong exfiltration resistance (`advantage = 0`)**: an exact-sanitizing firewall eliminates
all secret exfiltration (`Game.advantage = 0`) for every functionality-maintaining subversion
against every unbounded distinguisher `D`, even one that knows `sk`. -/
theorem exactSanitizing_keyExfiltration_advantage_eq_zero {PK SK M CT S : Type*}
    {g : KeyExfiltrationGame PK SK M CT S} {W : ReverseFirewall PK CT}
    (hW : ExactSanitizing g.scheme W) (hfm : FunctionalityMaintaining g.scheme g.sub)
    (D : KeyPair PK SK → CT → Game) :
    Game.advantage ((g.withFirewall W).run false D) ((g.withFirewall W).run true D) = 0 := by
  rw [exactSanitizing_keyExfiltration_run_eq hW hfm D false,
    exactSanitizing_keyExfiltration_run_eq hW hfm D true, Game.advantage_self]

/-- Under an exact-sanitizing firewall, uniform covert-bit recovery succeeds with exact probability
`1 / 2` for every functionality-maintaining subversion and every distinguisher `D`. -/
theorem exactSanitizing_bitRecovery_eq_half {PK SK M CT S : Type*}
    {g : KeyExfiltrationGame PK SK M CT S} {W : ReverseFirewall PK CT}
    (hW : ExactSanitizing g.scheme W) (hfm : FunctionalityMaintaining g.scheme g.sub)
    (D : KeyPair PK SK → CT → Game) :
    Pr[(g.withFirewall W).bitRecoveryGame D] = 1 / 2 := by
  have hgame : (g.withFirewall W).bitRecoveryGame D = PMF.uniformOfFintype Bool := by
    simp only [KeyExfiltrationGame.bitRecoveryGame,
      exactSanitizing_keyExfiltration_run_eq hW hfm D]
    exact Game.uniform_bool_bind_map_beq_const _
  rw [hgame, ← Game.coe_succProbability]
  simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

/-- Under an exact-sanitizing firewall, the subverted LR-CPA game is identically equal to the
honest LR-CPA game for every functionality-maintaining subversion and every adversary `A`. -/
theorem exactSanitizing_subvertedLRGame_eq {PK SK CT S σ : Type*} {M : Type}
    {scheme : RandomizedEncScheme PK SK M CT} {W : ReverseFirewall PK CT}
    {sub : SubvertedEnc PK M CT S}
    (hW : ExactSanitizing scheme W) (hfm : FunctionalityMaintaining scheme sub)
    (s : S) (A : LRAdversary PK M CT σ) (b : Bool) :
    subvertedLRGame scheme (W.wrapSub sub) s A b = lrGame scheme A b := by
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
  congr 1
  funext ch
  rw [exactSanitizing_wrapSub_enc hW hfm s hkp (ch.pair.select b)]

/-- Exact zero-loss LR-CPA advantage identity under an exact-sanitizing firewall. -/
theorem exactSanitizing_lr_advantage_eq {PK SK CT S σ : Type*} {M : Type}
    {scheme : RandomizedEncScheme PK SK M CT} {W : ReverseFirewall PK CT}
    {sub : SubvertedEnc PK M CT S}
    (hW : ExactSanitizing scheme W) (hfm : FunctionalityMaintaining scheme sub)
    (s : S) (A : LRAdversary PK M CT σ) :
    Game.advantage (subvertedLRGame scheme (W.wrapSub sub) s A false)
      (subvertedLRGame scheme (W.wrapSub sub) s A true) =
    Game.advantage (lrGame scheme A false) (lrGame scheme A true) := by
  rw [exactSanitizing_subvertedLRGame_eq hW hfm s A false,
    exactSanitizing_subvertedLRGame_eq hW hfm s A true]

/-- **Zero-loss LR-CPA security preservation (`Game.Indistinguishable`)**: if the honest scheme
family is LR-CPA indistinguishable for an adversary class `Admissible`, then wrapping any
functionality-maintaining subversion family with an exact-sanitizing firewall preserves LR-CPA
indistinguishability for the exact same adversary class `Admissible`. -/
theorem exactSanitizing_preserves_lr_indistinguishable
    {PK SK CT S σ : ℕ → Type*} {M : ℕ → Type} {Adversary : Type*}
    (scheme : ∀ n, RandomizedEncScheme (PK n) (SK n) (M n) (CT n))
    (W : ∀ n, ReverseFirewall (PK n) (CT n))
    (sub : ∀ n, SubvertedEnc (PK n) (M n) (CT n) (S n))
    (s : ∀ n, S n)
    (A : Adversary → ∀ n, LRAdversary (PK n) (M n) (CT n) (σ n))
    (Admissible : Adversary → Prop)
    (hW : ∀ n, ExactSanitizing (scheme n) (W n))
    (hfm : ∀ n, FunctionalityMaintaining (scheme n) (sub n))
    (hcpa : Game.Indistinguishable
      (fun adv n => lrGame (scheme n) (A adv n) false)
      (fun adv n => lrGame (scheme n) (A adv n) true) Admissible) :
    Game.Indistinguishable
      (fun adv n => subvertedLRGame (scheme n) ((W n).wrapSub (sub n)) (s n) (A adv n) false)
      (fun adv n => subvertedLRGame (scheme n) ((W n).wrapSub (sub n)) (s n) (A adv n) true)
      Admissible := by
  intro adv hadv
  exact (hcpa adv hadv).congr fun n =>
    (exactSanitizing_lr_advantage_eq (hW n) (hfm n) (s n) (A adv n)).symm

/-- **Zero-loss concrete LR-CPA security preservation (`Game.IndistinguishableWithError`)**:
an exact-sanitizing firewall preserves any concrete LR-CPA advantage bound `ε` with zero loss. -/
theorem exactSanitizing_preserves_lr_indistinguishableWithError
    {PK SK CT S σ : ℕ → Type*} {M : ℕ → Type} {Adversary : Type*}
    (scheme : ∀ n, RandomizedEncScheme (PK n) (SK n) (M n) (CT n))
    (W : ∀ n, ReverseFirewall (PK n) (CT n))
    (sub : ∀ n, SubvertedEnc (PK n) (M n) (CT n) (S n))
    (s : ∀ n, S n)
    (A : Adversary → ∀ n, LRAdversary (PK n) (M n) (CT n) (σ n))
    (Admissible : Adversary → Prop) (ε : ℕ → ℝ≥0)
    (hW : ∀ n, ExactSanitizing (scheme n) (W n))
    (hfm : ∀ n, FunctionalityMaintaining (scheme n) (sub n))
    (hcpa : Game.IndistinguishableWithError
      (fun adv n => lrGame (scheme n) (A adv n) false)
      (fun adv n => lrGame (scheme n) (A adv n) true) Admissible ε) :
    Game.IndistinguishableWithError
      (fun adv n => subvertedLRGame (scheme n) ((W n).wrapSub (sub n)) (s n) (A adv n) false)
      (fun adv n => subvertedLRGame (scheme n) ((W n).wrapSub (sub n)) (s n) (A adv n) true)
      Admissible ε := by
  intro adv hadv n
  rw [exactSanitizing_lr_advantage_eq (hW n) (hfm n) (s n) (A adv n)]
  exact hcpa adv hadv n

/-! ### Concrete ElGamal scheme, re-randomization firewall, and algorithm substitution attack -/

section ElGamal

open Cslib.Crypto.Protocols.ElGamalMixnet

variable (q : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Honest additive ElGamal encryption scheme over a `ZMod q`-module `G` with generator `g` and
secret-key distribution `keyDist`, built directly on `ElGamalMixnet.enc` and `ElGamalMixnet.dec`. -/
@[expose] noncomputable def honestElGamalScheme [NeZero q] (g : G) (keyDist : PMF (ZMod q)) :
    RandomizedEncScheme G (ZMod q) G (Ciphertext G) where
  keyGen := keyDist.map fun sk => ⟨sk • g, sk⟩
  enc pk m := (PMF.uniformOfFintype (ZMod q)).map (ElGamalMixnet.enc g pk m)
  dec := ElGamalMixnet.dec

/-- Honest ElGamal encryption decrypts correctly on every ciphertext in its support. -/
theorem honestElGamalScheme_correct [NeZero q] (g : G) (keyDist : PMF (ZMod q)) :
    (honestElGamalScheme q g keyDist).Correct := by
  intro kp hkp m ct hct
  simp only [honestElGamalScheme, PMF.mem_support_map_iff] at hkp hct
  obtain ⟨sk, -, rfl⟩ := hkp
  obtain ⟨r, -, rfl⟩ := hct
  exact dec_enc g m sk r

/-- The ElGamal re-randomization reverse firewall, instantiated directly from
`Cslib.Crypto.Protocols.ElGamalMixnet.reEncDist`. -/
@[expose] noncomputable def elGamalFirewall [NeZero q] (g : G) :
    ReverseFirewall G (Ciphertext G) where
  sanitize := reEncDist q g

/-- Re-randomization via `elGamalFirewall` preserves ElGamal decryption for every ciphertext. -/
theorem elGamalFirewall_sanitizeCorrect [NeZero q] (g : G) (keyDist : PMF (ZMod q)) :
    SanitizeCorrect (honestElGamalScheme q g keyDist) (elGamalFirewall q g) := by
  intro kp hkp ct ct' hct'
  simp only [honestElGamalScheme, PMF.mem_support_map_iff] at hkp
  obtain ⟨sk, -, rfl⟩ := hkp
  dsimp only [elGamalFirewall, reEncDist] at hct'
  rw [PMF.mem_support_map_iff] at hct'
  obtain ⟨r, -, rfl⟩ := hct'
  exact dec_reEnc g sk r ct

/-- **ElGamal reverse firewall functionality maintenance**: wrapping any functionality-maintaining
subverted ElGamal implementation with `elGamalFirewall` remains functionality-maintaining. -/
theorem elGamalFirewall_functionalityMaintaining [NeZero q] {S : Type*} (g : G)
    (keyDist : PMF (ZMod q)) {sub : SubvertedEnc G G (Ciphertext G) S}
    (hfm : FunctionalityMaintaining (honestElGamalScheme q g keyDist) sub) :
    FunctionalityMaintaining (honestElGamalScheme q g keyDist)
      ((elGamalFirewall q g).wrapSub sub) :=
  functionalityMaintaining_wrapSub (elGamalFirewall_sanitizeCorrect q g keyDist) hfm

/-- **ElGamal exact sanitization**: whenever `c ↦ c • g` is surjective, `elGamalFirewall` maps
every ciphertext decrypting to `m` to the exact honest ElGamal encryption law of `m`. -/
theorem elGamalFirewall_exactSanitizing [NeZero q] {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (keyDist : PMF (ZMod q)) :
    ExactSanitizing (honestElGamalScheme q g keyDist) (elGamalFirewall q g) := by
  intro kp hkp m ct hdec
  simp only [honestElGamalScheme, PMF.mem_support_map_iff] at hkp
  obtain ⟨sk, -, rfl⟩ := hkp
  dsimp only [honestElGamalScheme] at hdec ⊢
  have hbase : dec sk ct = dec sk (enc g (sk • g) m (0 : ZMod q)) := by
    rw [hdec, dec_enc]
  dsimp only [elGamalFirewall]
  rw [reEncDist_eq_of_dec_eq hg sk hbase, reEncDist]
  congr 1
  funext r
  rw [reEnc_enc, zero_add]

/-- **Prime-order ElGamal exact sanitization**: in any `ZMod q`-module of prime order `q` with
nonzero generator `g ≠ 0`, `elGamalFirewall` is exact-sanitizing. -/
theorem elGamalFirewall_primeOrder_exactSanitizing [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (keyDist : PMF (ZMod q)) :
    ExactSanitizing (honestElGamalScheme q g keyDist) (elGamalFirewall q g) :=
  elGamalFirewall_exactSanitizing q
    (ZMod.smul_left_bijective_of_card_eq hcard hg).surjective keyDist

/-- **Exact uniform fiber law of the firewalled subverter**: in a prime-order group with `g ≠ 0`,
every functionality-maintaining subverted ElGamal implementation wrapped with `elGamalFirewall`
produces the exact uniform distribution over `decFiber kp.sk m`. -/
theorem elGamalFirewall_wrapSub_eq_uniformOfFinset [Fact q.Prime] [Fintype G] [DecidableEq G]
    {S : Type*} (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0) (keyDist : PMF (ZMod q))
    {sub : SubvertedEnc G G (Ciphertext G) S}
    (hfm : FunctionalityMaintaining (honestElGamalScheme q g keyDist) sub)
    (s : S) {kp : KeyPair G (ZMod q)}
    (hkp : kp ∈ (honestElGamalScheme q g keyDist).keyGen.support) (m : G) :
    ((elGamalFirewall q g).wrapSub sub).enc s kp.pk m =
      PMF.uniformOfFinset (decFiber kp.sk m)
        ⟨enc g kp.pk m (0 : ZMod q), by
          simp only [honestElGamalScheme, PMF.mem_support_map_iff] at hkp
          obtain ⟨sk, -, rfl⟩ := hkp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dec_enc g m sk 0⟩⟩ := by
  have hkp' := hkp
  simp only [honestElGamalScheme, PMF.mem_support_map_iff] at hkp'
  obtain ⟨sk, -, rfl⟩ := hkp'
  rw [ReverseFirewall.wrapSub_enc]
  refine (Probability.PMF.bind_congr_on_support _ _ _ ?_).trans (PMF.bind_const _ _)
  intro ct hct
  have hdec : dec sk ct = m := hfm s ⟨sk • g, sk⟩ hkp m ct hct
  dsimp only [elGamalFirewall]
  rw [reEncDist_eq_uniformOfFinset hcard hg sk ct]
  simp only [hdec]

/-- **ElGamal CRF subversion undetectability (`advantage = 0`)**: against every unbounded watchdog
(even knowing `sk`), `elGamalFirewall` eliminates all detectability of every
functionality-maintaining subverted ElGamal implementation. -/
theorem elGamalFirewall_subversionDetect_advantage_eq_zero [NeZero q] {S : Type*} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (keyDist : PMF (ZMod q))
    (sub : SubvertedEnc G G (Ciphertext G) S)
    (hfm : FunctionalityMaintaining (honestElGamalScheme q g keyDist) sub)
    (secret : S) (msg : G) (D : KeyPair G (ZMod q) → Ciphertext G → Game) :
    Game.advantage
      ((SubversionDetectGame.withFirewall
        ⟨honestElGamalScheme q g keyDist, sub, secret, msg⟩
        (elGamalFirewall q g)).honestRun D)
      ((SubversionDetectGame.withFirewall
        ⟨honestElGamalScheme q g keyDist, sub, secret, msg⟩
        (elGamalFirewall q g)).subvertedRun D) = 0 :=
  exactSanitizing_subversionDetect_advantage_eq_zero
    (elGamalFirewall_exactSanitizing q hg keyDist) (honestElGamalScheme_correct q g keyDist) hfm D

/-- **ElGamal CRF strong exfiltration resistance (`advantage = 0`)**: against every unbounded
distinguisher (even knowing `sk`), `elGamalFirewall` eliminates all covert exfiltration for every
functionality-maintaining subverted ElGamal implementation. -/
theorem elGamalFirewall_keyExfiltration_advantage_eq_zero [NeZero q] {S : Type*} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (keyDist : PMF (ZMod q))
    (sub : SubvertedEnc G G (Ciphertext G) S)
    (hfm : FunctionalityMaintaining (honestElGamalScheme q g keyDist) sub)
    (secret₀ secret₁ : S) (msg : G) (D : KeyPair G (ZMod q) → Ciphertext G → Game) :
    Game.advantage
      ((KeyExfiltrationGame.withFirewall
        ⟨honestElGamalScheme q g keyDist, sub, secret₀, secret₁, msg⟩
        (elGamalFirewall q g)).run false D)
      ((KeyExfiltrationGame.withFirewall
        ⟨honestElGamalScheme q g keyDist, sub, secret₀, secret₁, msg⟩
        (elGamalFirewall q g)).run true D) = 0 :=
  exactSanitizing_keyExfiltration_advantage_eq_zero
    (elGamalFirewall_exactSanitizing q hg keyDist) hfm D

/-- **ElGamal CRF uniform bit-recovery resistance**: under `elGamalFirewall`, covert bit recovery
succeeds with exact probability `1 / 2`. -/
theorem elGamalFirewall_bitRecovery_eq_half [NeZero q] {S : Type*} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (keyDist : PMF (ZMod q))
    (sub : SubvertedEnc G G (Ciphertext G) S)
    (hfm : FunctionalityMaintaining (honestElGamalScheme q g keyDist) sub)
    (secret₀ secret₁ : S) (msg : G) (D : KeyPair G (ZMod q) → Ciphertext G → Game) :
    Pr[(KeyExfiltrationGame.withFirewall
      ⟨honestElGamalScheme q g keyDist, sub, secret₀, secret₁, msg⟩
      (elGamalFirewall q g)).bitRecoveryGame D] = 1 / 2 :=
  exactSanitizing_bitRecovery_eq_half
    (elGamalFirewall_exactSanitizing q hg keyDist) hfm D

/-- **ElGamal CRF exact LR-CPA advantage preservation**: for every functionality-maintaining
subversion `sub`, the firewalled subverted LR-CPA advantage equals the honest ElGamal LR-CPA
advantage exactly. -/
theorem elGamalFirewall_lr_advantage_eq [NeZero q] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    {S σ : Type*} {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g) (keyDist : PMF (ZMod q))
    (sub : SubvertedEnc G G (Ciphertext G) S)
    (hfm : FunctionalityMaintaining (honestElGamalScheme q g keyDist) sub)
    (s : S) (A : LRAdversary G G (Ciphertext G) σ) :
    Game.advantage
      (subvertedLRGame (honestElGamalScheme q g keyDist) ((elGamalFirewall q g).wrapSub sub)
        s A false)
      (subvertedLRGame (honestElGamalScheme q g keyDist) ((elGamalFirewall q g).wrapSub sub)
        s A true) =
    Game.advantage
      (lrGame (honestElGamalScheme q g keyDist) A false)
      (lrGame (honestElGamalScheme q g keyDist) A true) :=
  exactSanitizing_lr_advantage_eq (elGamalFirewall_exactSanitizing q hg keyDist) hfm s A

/-- **ElGamal CRF exact LR-CPA security equivalence (`Game.Indistinguishable`)**: wrapping any
functionality-maintaining subversion family with `elGamalFirewall` is LR-CPA secure for an
adversary class `Admissible` if and only if the honest ElGamal scheme family is LR-CPA secure for
`Admissible`. -/
theorem elGamalFirewall_lr_indistinguishable_iff
    {q : ℕ → ℕ} [∀ n, NeZero (q n)] {G : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    {S σ : ℕ → Type*} {Adversary : Type*}
    (g : ∀ n, G n) (hg : ∀ n, Function.Surjective fun c : ZMod (q n) => c • g n)
    (keyDist : ∀ n, PMF (ZMod (q n)))
    (sub : ∀ n, SubvertedEnc (G n) (G n) (Ciphertext (G n)) (S n))
    (s : ∀ n, S n)
    (hfm : ∀ n, FunctionalityMaintaining (honestElGamalScheme (q n) (g n) (keyDist n)) (sub n))
    (A : Adversary → ∀ n, LRAdversary (G n) (G n) (Ciphertext (G n)) (σ n))
    (Admissible : Adversary → Prop) :
    Game.Indistinguishable
      (fun adv n => subvertedLRGame (honestElGamalScheme (q n) (g n) (keyDist n))
        ((elGamalFirewall (q n) (g n)).wrapSub (sub n)) (s n) (A adv n) false)
      (fun adv n => subvertedLRGame (honestElGamalScheme (q n) (g n) (keyDist n))
        ((elGamalFirewall (q n) (g n)).wrapSub (sub n)) (s n) (A adv n) true)
      Admissible ↔
    Game.Indistinguishable
      (fun adv n => lrGame (honestElGamalScheme (q n) (g n) (keyDist n)) (A adv n) false)
      (fun adv n => lrGame (honestElGamalScheme (q n) (g n) (keyDist n)) (A adv n) true)
      Admissible := by
  have heq (adv : Adversary) (n : ℕ) :
      Game.advantage
        (subvertedLRGame (honestElGamalScheme (q n) (g n) (keyDist n))
          ((elGamalFirewall (q n) (g n)).wrapSub (sub n)) (s n) (A adv n) false)
        (subvertedLRGame (honestElGamalScheme (q n) (g n) (keyDist n))
          ((elGamalFirewall (q n) (g n)).wrapSub (sub n)) (s n) (A adv n) true) =
      Game.advantage
        (lrGame (honestElGamalScheme (q n) (g n) (keyDist n)) (A adv n) false)
        (lrGame (honestElGamalScheme (q n) (g n) (keyDist n)) (A adv n) true) :=
    elGamalFirewall_lr_advantage_eq (q n) (hg n) (keyDist n) (sub n) (hfm n) (s n) (A adv n)
  constructor
  · intro h adv hadm
    simpa only [heq adv] using h adv hadm
  · exact exactSanitizing_preserves_lr_indistinguishable
      (fun n => honestElGamalScheme (q n) (g n) (keyDist n))
      (fun n => elGamalFirewall (q n) (g n))
      sub s A Admissible
      (fun n => elGamalFirewall_exactSanitizing (q n) (hg n) (keyDist n))
      hfm

/-! ### Concrete ElGamal algorithm substitution attack (ASA) -/

/-- Concrete ElGamal algorithm substitution attack embedding a hidden bit `b : Bool` into the
ephemeral randomness (`r = 0` for `false`, `r = 1` for `true`). Every emitted ciphertext still
decrypts cleanly to `m`, while Big Brother recovers `b` from `ct.c₁ ≠ 0` without knowing `sk`. -/
@[expose] noncomputable def elGamalBitLeakASA (g : G) :
    SubvertedEnc G G (Ciphertext G) Bool where
  enc b pk m := PMF.pure (enc g pk m (if b then (1 : ZMod q) else 0))

/-- Public-only Big-Brother extractor reading the embedded covert bit from `ct.c₁ ≠ 0` (ignoring
`kp.sk`). -/
@[expose] noncomputable def elGamalBitExtractor [DecidableEq G] {SK : Type*} :
    KeyPair G SK → Ciphertext G → Game :=
  fun _ ct => PMF.pure (decide (ct.c₁ ≠ 0))

/-- **Functionality maintenance of the ElGamal ASA**: `elGamalBitLeakASA` decrypts to the intended
plaintext `m` with probability `1` for every secret bit, generated key pair, and message. -/
theorem elGamalBitLeakASA_functionalityMaintaining [NeZero q] (g : G) (keyDist : PMF (ZMod q)) :
    FunctionalityMaintaining (honestElGamalScheme q g keyDist) (elGamalBitLeakASA q g) := by
  intro b kp hkp m ct hct
  simp only [honestElGamalScheme, PMF.mem_support_map_iff] at hkp
  obtain ⟨sk, -, rfl⟩ := hkp
  simp only [elGamalBitLeakASA, PMF.mem_support_pure_iff] at hct
  subst hct
  exact dec_enc g m sk _

/-- Evaluating `KeyExfiltrationGame.run` on `elGamalBitLeakASA` with `elGamalBitExtractor`
recovers the exact challenge bit `b` deterministically whenever `g ≠ 0`. -/
theorem elGamalBitLeakASA_run_eq_pure [NeZero q] [DecidableEq G] {g : G} (hg : g ≠ 0)
    (keyDist : PMF (ZMod q)) (msg : G) (b : Bool) :
    (KeyExfiltrationGame.mk (honestElGamalScheme q g keyDist) (elGamalBitLeakASA q g)
      false true msg).run b elGamalBitExtractor = PMF.pure b := by
  simp only [KeyExfiltrationGame.run, elGamalBitLeakASA, elGamalBitExtractor, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp _ => ?_
  cases b
  · change PMF.pure (decide ((0 : ZMod q) • g ≠ 0)) = PMF.pure false
    simp [zero_smul]
  · change PMF.pure (decide ((1 : ZMod q) • g ≠ 0)) = PMF.pure true
    simp [one_smul, hg]

/-- **Unfirewalled ASA break (`Game.advantage = 1`)**: without a firewall (equivalently under the
passthrough firewall `ReverseFirewall.id`), `elGamalBitLeakASA` leaks a hidden bit with exact
`Game.advantage = 1` whenever `g ≠ 0`. -/
theorem elGamalBitLeakASA_exfiltration_advantage_eq_one [NeZero q] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (keyDist : PMF (ZMod q)) (msg : G) :
    Game.advantage
      ((KeyExfiltrationGame.mk (honestElGamalScheme q g keyDist) (elGamalBitLeakASA q g)
        false true msg).run false elGamalBitExtractor)
      ((KeyExfiltrationGame.mk (honestElGamalScheme q g keyDist) (elGamalBitLeakASA q g)
        false true msg).run true elGamalBitExtractor) = 1 := by
  rw [elGamalBitLeakASA_run_eq_pure q hg keyDist msg false,
    elGamalBitLeakASA_run_eq_pure q hg keyDist msg true,
    Game.advantage_pure_of_ne Bool.false_ne_true]

/-- **Unfirewalled ASA exact bit recovery (`Pr = 1`)**: without a firewall, `elGamalBitExtractor`
recovers a uniformly chosen covert bit with exact probability `1`. -/
theorem elGamalBitLeakASA_bitRecovery_eq_one [NeZero q] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (keyDist : PMF (ZMod q)) (msg : G) :
    Pr[(KeyExfiltrationGame.mk (honestElGamalScheme q g keyDist) (elGamalBitLeakASA q g)
      false true msg).bitRecoveryGame elGamalBitExtractor] = 1 := by
  rw [← Game.coe_succProbability, KeyExfiltrationGame.bitRecoveryGame,
    Game.succProbability_uniform_bool_beq,
    elGamalBitLeakASA_run_eq_pure q hg keyDist msg false,
    elGamalBitLeakASA_run_eq_pure q hg keyDist msg true]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
    PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero]
  norm_num

end ElGamal

/-! ### Checked boundary and non-vacuity witnesses on `ZMod 5` -/

section ConcreteWitnesses

open Cslib.Crypto.Protocols.ElGamalMixnet

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def zmod5ElGamalScheme :
    RandomizedEncScheme (ZMod 5) (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) :=
  honestElGamalScheme 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5))

private noncomputable def zmod5ExfiltrationGame (msg : ZMod 5) :
    KeyExfiltrationGame (ZMod 5) (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Bool where
  scheme := zmod5ElGamalScheme
  sub := elGamalBitLeakASA 5 (1 : ZMod 5)
  secret₀ := false
  secret₁ := true
  msg := msg

-- Negative attack witness: passthrough `ReverseFirewall.id` fails exfiltration with advantage `1`.
private example (msg : ZMod 5) :
    let g := (zmod5ExfiltrationGame msg).withFirewall
      (ReverseFirewall.id (ZMod 5) (Ciphertext (ZMod 5)))
    Game.advantage (g.run false elGamalBitExtractor) (g.run true elGamalBitExtractor) = 1 := by
  dsimp only
  rw [KeyExfiltrationGame.withFirewall_id]
  exact elGamalBitLeakASA_exfiltration_advantage_eq_one 5 (by decide)
    (PMF.uniformOfFintype (ZMod 5)) msg

-- Non-vacuity witness: `zmod5ElGamalScheme` is correct and `elGamalFirewall 5 1` preserves
-- functionality and achieves exact `Game.advantage = 0` on `zmod5ExfiltrationGame`.
private example (msg : ZMod 5) (D : KeyPair (ZMod 5) (ZMod 5) → Ciphertext (ZMod 5) → Game) :
    let g := (zmod5ExfiltrationGame msg).withFirewall (elGamalFirewall 5 (1 : ZMod 5))
    zmod5ElGamalScheme.Correct ∧
      FunctionalityMaintaining zmod5ElGamalScheme
        ((elGamalFirewall 5 (1 : ZMod 5)).wrapSub (elGamalBitLeakASA 5 (1 : ZMod 5))) ∧
      Game.advantage (g.run false D) (g.run true D) = 0 :=
  ⟨honestElGamalScheme_correct 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5)),
    elGamalFirewall_functionalityMaintaining 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5))
      (elGamalBitLeakASA_functionalityMaintaining 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5))),
    exactSanitizing_keyExfiltration_advantage_eq_zero
      (elGamalFirewall_primeOrder_exactSanitizing 5 (ZMod.card 5) (by decide)
        (PMF.uniformOfFintype (ZMod 5)))
      (elGamalBitLeakASA_functionalityMaintaining 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5))) D⟩

-- Boundary witness (`g = 0` necessity): with degenerate generator `g = 0`, `elGamalFirewall 5 0`
-- fails exfiltration resistance with exact `Game.advantage = 1`.
private example (msg : ZMod 5) :
    let scheme := honestElGamalScheme 5 (0 : ZMod 5) (PMF.pure (0 : ZMod 5))
    let sub : SubvertedEnc (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Bool :=
      ⟨fun b _ m => PMF.pure ⟨if b then 1 else 0, m⟩⟩
    let g := KeyExfiltrationGame.withFirewall ⟨scheme, sub, false, true, msg⟩
      (elGamalFirewall 5 (0 : ZMod 5))
    FunctionalityMaintaining scheme sub ∧
      Game.advantage (g.run false elGamalBitExtractor) (g.run true elGamalBitExtractor) = 1 := by
  refine ⟨?_, ?_⟩
  · intro b kp hkp m ct hct
    simp only [honestElGamalScheme, PMF.mem_support_map_iff] at hkp
    obtain ⟨sk, hsk, rfl⟩ := hkp
    rw [PMF.mem_support_pure_iff] at hsk
    subst hsk
    rw [PMF.mem_support_pure_iff] at hct
    subst hct
    change m - (0 : ZMod 5) • _ = m
    simp
  · have hre (ct : Ciphertext (ZMod 5)) : reEncDist 5 (0 : ZMod 5) 0 ct = PMF.pure ct := by
      have hfun : (fun r : ZMod 5 => reEnc (0 : ZMod 5) 0 r ct) = Function.const _ ct := by
        funext r
        change ct + ⟨r • (0 : ZMod 5), r • (0 : ZMod 5) + 0⟩ = ct
        have hz : (⟨r • (0 : ZMod 5), r • (0 : ZMod 5) + 0⟩ : Ciphertext (ZMod 5)) = 0 := by
          simp only [smul_zero, add_zero]
          rfl
        rw [hz, add_zero]
      rw [reEncDist, hfun, PMF.map_const]
    have hrun (b : Bool) :
        (KeyExfiltrationGame.withFirewall
          ⟨honestElGamalScheme 5 (0 : ZMod 5) (PMF.pure 0),
            ⟨fun c _ m => PMF.pure ⟨if c then 1 else 0, m⟩⟩, false, true, msg⟩
          (elGamalFirewall 5 (0 : ZMod 5))).run b elGamalBitExtractor = PMF.pure b := by
      simp only [KeyExfiltrationGame.withFirewall, KeyExfiltrationGame.run,
        ReverseFirewall.wrapScheme_keyGen, honestElGamalScheme, ReverseFirewall.wrapSub_enc,
        elGamalFirewall, PMF.pure_map, PMF.pure_bind, smul_zero, hre, elGamalBitExtractor]
      congr 1
      cases b <;> simp
    rw [hrun false, hrun true, Game.advantage_pure_of_ne Bool.false_ne_true]

private noncomputable def zmod5DetectGame (msg : ZMod 5) :
    SubversionDetectGame (ZMod 5) (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Bool where
  scheme := zmod5ElGamalScheme
  sub := elGamalBitLeakASA 5 (1 : ZMod 5)
  secret := false
  msg := msg

private noncomputable def zmod5ZeroC1Watchdog :
    KeyPair (ZMod 5) (ZMod 5) → Ciphertext (ZMod 5) → Game :=
  fun _ ct => PMF.pure (decide (ct.c₁ = 0))

-- Negative attack witness (`SubversionDetectGame`): under `ReverseFirewall.id`,
-- `zmod5ZeroC1Watchdog` detects `elGamalBitLeakASA` with exact `Game.advantage = 4 / 5`.
private example (msg : ZMod 5) :
    let g := (zmod5DetectGame msg).withFirewall
      (ReverseFirewall.id (ZMod 5) (Ciphertext (ZMod 5)))
    Game.advantage (g.honestRun zmod5ZeroC1Watchdog)
      (g.subvertedRun zmod5ZeroC1Watchdog) = 4 / 5 := by
  dsimp only
  rw [SubversionDetectGame.withFirewall_id]
  have hsub : (zmod5DetectGame msg).subvertedRun zmod5ZeroC1Watchdog = PMF.pure true := by
    simp only [SubversionDetectGame.subvertedRun, zmod5DetectGame, elGamalBitLeakASA,
      zmod5ZeroC1Watchdog, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp _ => ?_
    change PMF.pure (decide ((0 : ZMod 5) • (1 : ZMod 5) = 0)) = PMF.pure true
    simp
  have hhon : (zmod5DetectGame msg).honestRun zmod5ZeroC1Watchdog =
      (PMF.uniformOfFintype (ZMod 5)).map fun r => decide (r = 0) := by
    simp only [SubversionDetectGame.honestRun, zmod5DetectGame, zmod5ElGamalScheme,
      honestElGamalScheme, PMF.bind_map, Function.comp_def]
    have hinner (sk : ZMod 5) :
        ((PMF.uniformOfFintype (ZMod 5)).bind fun r =>
          zmod5ZeroC1Watchdog ⟨sk • 1, sk⟩ (enc 1 (sk • 1) msg r)) =
        (PMF.uniformOfFintype (ZMod 5)).map fun r => decide (r = 0) := by
      have hfn (r : ZMod 5) :
          zmod5ZeroC1Watchdog ⟨sk • 1, sk⟩ (enc 1 (sk • 1) msg r) =
            PMF.pure (decide (r = 0)) := by
        change PMF.pure (decide (r • (1 : ZMod 5) = 0)) = PMF.pure (decide (r = 0))
        simp [smul_eq_mul]
      simp only [hfn]
      exact PMF.bind_pure_comp (fun r : ZMod 5 => decide (r = 0)) (PMF.uniformOfFintype (ZMod 5))
    simp only [hinner, PMF.bind_const]
  have hpHon : Game.succProbability ((PMF.uniformOfFintype (ZMod 5)).map fun r => decide (r = 0)) =
      (5 : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, Probability.PMF.map_decide_eq_apply_true,
      PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast,
      Nat.cast_ofNat]
  have hpTrue : Game.succProbability (PMF.pure true) = 1 := by
    simp [Game.succProbability]
  rw [hsub, hhon, ← NNReal.coe_inj, Game.coe_advantage, hpHon, hpTrue]
  norm_num

-- Non-vacuity witness (`SubversionDetectGame`): `elGamalFirewall 5 1` achieves exact
-- `Game.advantage = 0`.
private example (msg : ZMod 5) (D : KeyPair (ZMod 5) (ZMod 5) → Ciphertext (ZMod 5) → Game) :
    let g := (zmod5DetectGame msg).withFirewall (elGamalFirewall 5 (1 : ZMod 5))
    Game.advantage (g.honestRun D) (g.subvertedRun D) = 0 :=
  exactSanitizing_subversionDetect_advantage_eq_zero
    (elGamalFirewall_primeOrder_exactSanitizing 5 (ZMod.card 5) (by decide)
      (PMF.uniformOfFintype (ZMod 5)))
    (honestElGamalScheme_correct 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5)))
    (elGamalBitLeakASA_functionalityMaintaining 5 (1 : ZMod 5)
      (PMF.uniformOfFintype (ZMod 5))) D

private noncomputable def zmod5ClearTextLRAdversary :
    LRAdversary (ZMod 5) (ZMod 5) (Ciphertext (ZMod 5)) Unit where
  choose _ := PMF.pure ⟨⟨0, 1⟩, ()⟩
  guess _ ct := PMF.pure (decide (ct.c₂ = 1))

-- Negative attack witness (`subvertedLRGame`): under `ReverseFirewall.id`, `elGamalBitLeakASA 5 1`
-- emits clear-text ciphertexts on `secret = false`, giving exact `Game.advantage = 1`.
private example :
    Game.advantage
      (subvertedLRGame zmod5ElGamalScheme
        ((ReverseFirewall.id (ZMod 5) (Ciphertext (ZMod 5))).wrapSub
          (elGamalBitLeakASA 5 (1 : ZMod 5)))
        false zmod5ClearTextLRAdversary false)
      (subvertedLRGame zmod5ElGamalScheme
        ((ReverseFirewall.id (ZMod 5) (Ciphertext (ZMod 5))).wrapSub
          (elGamalBitLeakASA 5 (1 : ZMod 5)))
        false zmod5ClearTextLRAdversary true) = 1 := by
  have hgame (b : Bool) :
      subvertedLRGame zmod5ElGamalScheme
        ((ReverseFirewall.id (ZMod 5) (Ciphertext (ZMod 5))).wrapSub
          (elGamalBitLeakASA 5 (1 : ZMod 5)))
        false zmod5ClearTextLRAdversary b = PMF.pure b := by
    simp only [subvertedLRGame, ReverseFirewall.id_wrapSub, elGamalBitLeakASA,
      zmod5ClearTextLRAdversary, PMF.pure_bind, Bool.false_eq_true, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp _ => ?_
    cases b
    · change PMF.pure (decide ((0 : ZMod 5) • kp.pk + (0 : ZMod 5) = 1)) = PMF.pure false
      simp
    · change PMF.pure (decide ((0 : ZMod 5) • kp.pk + (1 : ZMod 5) = 1)) = PMF.pure true
      simp
  rw [hgame false, hgame true, Game.advantage_pure_of_ne Bool.false_ne_true]

-- Negative attack witness (`lrGame`): with degenerate secret key `sk = 0`, honest `lrGame`
-- leaks the plaintext in `ct.c₂`, giving exact `Game.advantage = 1`.
private example :
    let scheme := honestElGamalScheme 5 (1 : ZMod 5) (PMF.pure (0 : ZMod 5))
    Game.advantage
      (lrGame scheme zmod5ClearTextLRAdversary false)
      (lrGame scheme zmod5ClearTextLRAdversary true) = 1 := by
  have hgame (b : Bool) :
      lrGame (honestElGamalScheme 5 (1 : ZMod 5) (PMF.pure (0 : ZMod 5)))
        zmod5ClearTextLRAdversary b = PMF.pure b := by
    simp only [lrGame, honestElGamalScheme, zmod5ClearTextLRAdversary, PMF.pure_map, PMF.pure_bind,
      PMF.bind_map, Function.comp_def]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    cases b
    · change PMF.pure (decide (r • ((0 : ZMod 5) • (1 : ZMod 5)) + 0 = 1)) = PMF.pure false
      simp
    · change PMF.pure (decide (r • ((0 : ZMod 5) • (1 : ZMod 5)) + 1 = 1)) = PMF.pure true
      simp
  dsimp only
  rw [hgame false, hgame true, Game.advantage_pure_of_ne Bool.false_ne_true]

-- Non-vacuity witness (`lrGame` & `subvertedLRGame`): on `ZMod 5`, both honest `lrGame` and
-- `elGamalFirewall 5 1`-wrapped `subvertedLRGame` have `Game.advantage ≤ 1 / 5`.
private example :
    Game.advantage
      (lrGame zmod5ElGamalScheme zmod5ClearTextLRAdversary false)
      (lrGame zmod5ElGamalScheme zmod5ClearTextLRAdversary true) ≤ (5 : ℝ≥0)⁻¹ ∧
    Game.advantage
      (subvertedLRGame zmod5ElGamalScheme
        ((elGamalFirewall 5 (1 : ZMod 5)).wrapSub (elGamalBitLeakASA 5 (1 : ZMod 5)))
        false zmod5ClearTextLRAdversary false)
      (subvertedLRGame zmod5ElGamalScheme
        ((elGamalFirewall 5 (1 : ZMod 5)).wrapSub (elGamalBitLeakASA 5 (1 : ZMod 5)))
        false zmod5ClearTextLRAdversary true) ≤ (5 : ℝ≥0)⁻¹ := by
  have hlr :
      Game.advantage
        (lrGame zmod5ElGamalScheme zmod5ClearTextLRAdversary false)
        (lrGame zmod5ElGamalScheme zmod5ClearTextLRAdversary true) ≤ (5 : ℝ≥0)⁻¹ := by
    have hunf (b : Bool) :
        lrGame zmod5ElGamalScheme zmod5ClearTextLRAdversary b =
          (PMF.uniformOfFintype (ZMod 5)).bind fun sk =>
            (PMF.uniformOfFintype (ZMod 5)).bind fun r =>
              PMF.pure (decide (r * sk + (bif b then (1 : ZMod 5) else 0) = 1)) := by
      simp only [lrGame, zmod5ElGamalScheme, honestElGamalScheme, zmod5ClearTextLRAdversary,
        PMF.bind_map, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun r => ?_))
      cases b
      · change PMF.pure (decide (r • (sk • (1 : ZMod 5)) + 0 = 1)) = _
        simp only [smul_eq_mul, mul_one, Bool.cond_false]
      · change PMF.pure (decide (r • (sk • (1 : ZMod 5)) + 1 = 1)) = _
        simp only [smul_eq_mul, mul_one, Bool.cond_true]
    rw [hunf false, hunf true]
    simp only [Bool.cond_false, Bool.cond_true]
    have hagree : ∀ sk : ZMod 5, sk ∉ ({0} : Finset (ZMod 5)) →
        ((PMF.uniformOfFintype (ZMod 5)).bind fun r =>
          PMF.pure (decide (r * sk + 0 = 1))) =
        ((PMF.uniformOfFintype (ZMod 5)).bind fun r =>
          PMF.pure (decide (r * sk + 1 = 1))) := by
      intro sk hsk
      have hne : sk ≠ 0 := by simpa using hsk
      have hshift (r : ZMod 5) : (r + sk⁻¹) * sk + 0 = r * sk + 1 := by
        rw [add_zero, add_mul, inv_mul_cancel₀ hne]
      simpa only [Equiv.coe_addRight, hshift] using
        (Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight sk⁻¹)
          (fun r : ZMod 5 => PMF.pure (decide (r * sk + 0 = 1)))).symm
    have hbound := Game.advantage_bind_uniformOfFintype_of_notMem_le
      ({0} : Finset (ZMod 5)) _ _ hagree
    simpa only [Finset.card_singleton, Nat.cast_one, ZMod.card, Nat.cast_ofNat, one_div] using
      hbound
  have heq := elGamalFirewall_lr_advantage_eq 5
    (ZMod.smul_left_bijective_of_card_eq (ZMod.card 5) (by decide : (1 : ZMod 5) ≠ 0)).surjective
    (PMF.uniformOfFintype (ZMod 5)) (elGamalBitLeakASA 5 (1 : ZMod 5))
    (elGamalBitLeakASA_functionalityMaintaining 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5)))
    false zmod5ClearTextLRAdversary
  exact ⟨hlr, heq.symm ▸ hlr⟩

end ConcreteWitnesses

end Cslib.Crypto.Protocols.Subversion
