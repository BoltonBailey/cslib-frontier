/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
public import CslibFrontier.Crypto.Protocols.Subversion.ReverseFirewall
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum

/-!
# Sender-Deniable Encryption

This module formalizes **sender-deniable encryption** (after [CanettiDworkNaorOstrovsky1997]):
an encryption scheme equipped with an explicit faking algorithm `fake` that, given a real
encryption `ct = enc pk m_real r_real` and an alternative message `m_fake`, generates plausible
fake encryption randomness `r*` making `(pk, m_fake, r*, ct)` indistinguishable from an honest
encryption of `m_fake`.

## Main definitions

* `DeniabilityView`, `SenderDeniableScheme`: public-key sender-deniable encryption schemes over
  `Cslib.Crypto.Protocols.Subversion.KeyPair` with explicit uniform encryption coins `R` and
  faking algorithm `fake`.
* `PerfectlyCorrect`, `CorrectWithError`, `deniabilityRealGame`, `deniabilityFakeGame`,
  `SenderDeniableWithError`, `SenderDeniable`, `consistencyCheck`: canonical
  `Cslib.Crypto.Game`-based sender-deniability games and ciphertext-consistency coercer.
* `TranslucentSet`, `CDNOCoins`, `cdnoScheme`, `cdnoHybridGame`, `translucentChallengeGame`,
  `cdnoSlotDistinguisher`: the `2 * n`-slot translucent-set parity bit-encryption construction of
  [CanettiDworkNaorOstrovsky1997] and its single-slot translucency reduction distinguisher.
* `SymmetricDeniableScheme`, `otpDeniableScheme`: exact perfectly sender-deniable group-mask /
  one-time-pad scheme.

## Main results

* `perfectlyCorrect_iff_correctWithError_zero`,
  `advantage_consistencyCheck_eq_one_of_perfectCorrect`,
  `advantage_consistencyCheck_eq_one_of_correctWithError_zero`,
  `not_senderDeniableWithError_of_perfectCorrect`,
  `not_senderDeniableWithError_of_correctWithError_zero`,
  `not_senderDeniable_of_perfectCorrect`,
  `not_senderDeniable_of_correctWithError_zero`:
  every zero-error public-key `SenderDeniableScheme` (`PerfectlyCorrect S`, equivalently
  `CorrectWithError S 0` under uniform encryption coins) fails sender-deniability with
  `Game.advantage = 1` against `consistencyCheck` for every faking algorithm and any
  `m_real ≠ m_fake` (and fails asymptotic `SenderDeniable` whenever `consistencyCheck` is
  admissible and `∀ᶠ n, m_real n ≠ m_fake n`), instantiated on binding encryption and ElGamal.
* `cdnoScheme_correctWithError`: the `2 * n`-slot CDNO parity scheme has decryption error at most
  `(2 * n) * δ` for false-positive density `δ`.
* `cdnoScheme_hybrid_advantage_le`, `cdnoScheme_advantage_le_inv_add_hybrid`,
  `translucentChallengeGame_false_cdnoSlotDistinguisher`,
  `translucentChallengeGame_true_cdnoSlotDistinguisher`,
  `cdnoScheme_consistencyCheck_advantage_le`: unconditional `1 / n` count-shift hybrid bound,
  triangle-inequality decomposition, exact single-slot black-box translucency reduction identities
  for `cdnoSlotDistinguisher`, and unconditional `≤ 1 / n` consistency-check bound for every
  translucent set.
* `otpDeniableScheme_correct`, `otpDeniableScheme_deniability_advantage_eq_zero`: exact
  correctness and exact `Game.advantage = 0` sender-deniability of the one-time-pad / group-mask
  scheme over any finite additive group.

## Scope

In a public-key `SenderDeniableScheme`, honest encryption coins are drawn uniformly from `R`
(`PMF.uniformOfFintype R`), so every coin `r : R` lies in the support and zero decryption error
(`CorrectWithError S 0`, equivalent to `PerfectlyCorrect S`) makes sender-deniability impossible
(`advantage_consistencyCheck_eq_one_of_correctWithError_zero`). Because statistical translucency
against unbounded tests trades off against false-positive density `δ`, we prove the unconditional
`(n : ℝ≥0)⁻¹` count-shift hybrid bound, the exact single-slot black-box translucency reduction
identities for `cdnoSlotDistinguisher`, and the unconditional `(n : ℝ≥0)⁻¹` consistency-check
bound. Computational PPT translucent-set instantiations, PPT certification of
`cdnoSlotDistinguisher`, interactive receiver/bi-deniable schemes, and independent primary-source
verification remain open under #18400 (cf. #5293); when lifting `SenderDeniableScheme` to the
computational PPT setting in #18400, the coin space `R` must be raw uniform coins `BitString l`
or an obliviously/invertibly sampleable coin space so that no internal sampling coins remain
hidden from the coercer.

## References

* [R. Canetti, C. Dwork, M. Naor, R. Ostrovsky, *Deniable
  Encryption*][CanettiDworkNaorOstrovsky1997].
-/

public section

namespace Cslib.Crypto.Protocols.Subversion.Deniable

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Public-key sender-deniable encryption framework -/

/-- The transcript handed to a coercer in the sender-deniability game: public key, claimed message,
opened encryption coins, and ciphertext. -/
@[ext]
structure DeniabilityView (PK M R CT : Type*) where
  /-- Public key of the receiver. -/
  pk : PK
  /-- Plaintext claimed by the sender (`m_fake`). -/
  msg : M
  /-- Random coins revealed by the sender (`r*`). -/
  coins : R
  /-- Ciphertext observed on the channel. -/
  ct : CT

/-- A public-key sender-deniable encryption scheme with explicit uniform encryption randomness `R`,
deterministic encryption `enc`, decryption `dec`, and randomized faking algorithm
`fake pk m_real r_real m_fake ct`. -/
structure SenderDeniableScheme (PK SK M R CT : Type*) where
  /-- Key-pair generation distribution. -/
  keyGen : PMF (KeyPair PK SK)
  /-- Deterministic encryption mapping `(pk, m, r)` to a ciphertext. -/
  enc : PK → M → R → CT
  /-- Deterministic decryption mapping `(sk, ct)` to a plaintext. -/
  dec : SK → CT → M
  /-- Randomized faking algorithm producing fake coins `r*` explaining `ct` as an encryption of
  `m_fake`. -/
  fake : PK → M → R → M → CT → PMF R

section Framework

variable {PK SK M R CT : Type*}

/-- Worst-case zero-error decryption correctness across all keys in `keyGen.support`, all
messages, and all random coins `r : R`. -/
@[expose] def PerfectlyCorrect (S : SenderDeniableScheme PK SK M R CT) : Prop :=
  ∀ kp ∈ S.keyGen.support, ∀ (m : M) (r : R), S.dec kp.sk (S.enc kp.pk m r) = m

/-- Boolean experiment outputting `true` iff decrypting an honest encryption of `m` under `kp`
with uniform encryption coins fails to recover `m`. -/
@[expose] noncomputable def decryptionErrorGame [DecidableEq M] [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (kp : KeyPair PK SK) (m : M) : Game :=
  (PMF.uniformOfFintype R).map fun r => decide (S.dec kp.sk (S.enc kp.pk m r) ≠ m)

/-- Probabilistic decryption correctness with error at most `ε : ℝ≥0` on every generated key pair
and plaintext. -/
@[expose] def CorrectWithError [DecidableEq M] [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (ε : ℝ≥0) : Prop :=
  ∀ kp ∈ S.keyGen.support, ∀ m : M, Game.succProbability (decryptionErrorGame S kp m) ≤ ε

/-- Under uniform encryption coins over a nonempty finite space `R`, worst-case zero decryption
error (`PerfectlyCorrect S`) is equivalent to probabilistic zero decryption error
(`CorrectWithError S 0`). -/
theorem perfectlyCorrect_iff_correctWithError_zero [DecidableEq M] [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) :
    PerfectlyCorrect S ↔ CorrectWithError S 0 := by
  simp only [PerfectlyCorrect, CorrectWithError, nonpos_iff_eq_zero,
    Game.succProbability_eq_zero_iff, decryptionErrorGame, Probability.PMF.map_eq_pure_iff,
    Probability.PMF.mem_support_uniformOfFintype, forall_true_left,
    decide_eq_false_iff_not, ne_eq, not_not]

/-- Real-world coercer view: sample `kp ← S.keyGen` and uniform encryption coins `r : R`, then
encrypt `m_fake`. -/
@[expose] noncomputable def deniabilityRealView [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (m_fake : M) : PMF (DeniabilityView PK M R CT) :=
  S.keyGen.bind fun kp =>
    (PMF.uniformOfFintype R).map fun r => ⟨kp.pk, m_fake, r, S.enc kp.pk m_fake r⟩

/-- Faked-world coercer view: sample `kp ← S.keyGen` and uniform encryption coins `r_real : R`,
encrypt `m_real` as `ct`, and sample fake coins `r* ← S.fake ... ct`. -/
@[expose] noncomputable def deniabilityFakeView [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (m_real m_fake : M) :
    PMF (DeniabilityView PK M R CT) :=
  S.keyGen.bind fun kp =>
    (PMF.uniformOfFintype R).bind fun r_real =>
      let ct := S.enc kp.pk m_real r_real
      (S.fake kp.pk m_real r_real m_fake ct).map fun r_fake => ⟨kp.pk, m_fake, r_fake, ct⟩

/-- Real-world sender-deniability game for coercer `D`. -/
@[expose] noncomputable def deniabilityRealGame [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (m_fake : M)
    (D : DeniabilityView PK M R CT → Game) : Game :=
  (deniabilityRealView S m_fake).bind D

/-- Faked-world sender-deniability game for coercer `D`. -/
@[expose] noncomputable def deniabilityFakeGame [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (m_real m_fake : M)
    (D : DeniabilityView PK M R CT → Game) : Game :=
  (deniabilityFakeView S m_real m_fake).bind D

/-- Concrete `ε`-bounded sender-deniability against every coercer `D`. -/
@[expose] def SenderDeniableWithError [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (ε : ℝ≥0) : Prop :=
  ∀ (m_real m_fake : M) (D : DeniabilityView PK M R CT → Game),
    Game.advantage (deniabilityRealGame S m_fake D) (deniabilityFakeGame S m_real m_fake D) ≤ ε

/-- Public ciphertext-consistency coercer checking whether re-encrypting `v.msg` with opened
randomness `v.coins` reproduces `v.ct`. -/
@[expose] noncomputable def consistencyCheck [DecidableEq CT]
    (S : SenderDeniableScheme PK SK M R CT) : DeniabilityView PK M R CT → Game :=
  fun v => PMF.pure (decide (S.enc v.pk v.msg v.coins = v.ct))

/-- In the real world, `consistencyCheck` always returns `true`. -/
theorem deniabilityRealGame_consistencyCheck [DecidableEq CT] [Fintype R] [Nonempty R]
    (S : SenderDeniableScheme PK SK M R CT) (m_fake : M) :
    deniabilityRealGame S m_fake (consistencyCheck S) = PMF.pure true := by
  rw [deniabilityRealGame, deniabilityRealView]
  simp only [pmf_norm, consistencyCheck]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => by simp

/-- **Impossibility of zero-error public-key sender-deniability**: if `S` has worst-case zero
decryption error (`PerfectlyCorrect S`), then for every `m_real ≠ m_fake` and every faking
algorithm `S.fake`, the public consistency check distinguishes real from fake with exact
`Game.advantage = 1`. -/
theorem advantage_consistencyCheck_eq_one_of_perfectCorrect [DecidableEq CT]
    [Fintype R] [Nonempty R] {S : SenderDeniableScheme PK SK M R CT} (hcorr : PerfectlyCorrect S)
    {m_real m_fake : M} (hne : m_real ≠ m_fake) :
    Game.advantage
      (deniabilityRealGame S m_fake (consistencyCheck S))
      (deniabilityFakeGame S m_real m_fake (consistencyCheck S)) = 1 := by
  have hfake : deniabilityFakeGame S m_real m_fake (consistencyCheck S) = PMF.pure false := by
    rw [deniabilityFakeGame, deniabilityFakeView]
    simp only [pmf_norm, consistencyCheck]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun r_real _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun r_fake _ => ?_
    have hneq : S.enc kp.pk m_fake r_fake ≠ S.enc kp.pk m_real r_real := by
      intro heq
      have hdec := congrArg (S.dec kp.sk) heq
      rw [hcorr kp hkp m_fake r_fake, hcorr kp hkp m_real r_real] at hdec
      exact hne hdec.symm
    simp [hneq]
  rw [deniabilityRealGame_consistencyCheck, hfake,
    Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- **Impossibility of zero-error public-key sender-deniability** (from probabilistic zero error):
if `CorrectWithError S 0`, then for every `m_real ≠ m_fake` and every faking algorithm `S.fake`,
the public consistency check distinguishes real from fake with exact `Game.advantage = 1`. -/
theorem advantage_consistencyCheck_eq_one_of_correctWithError_zero
    [DecidableEq M] [DecidableEq CT] [Fintype R] [Nonempty R]
    {S : SenderDeniableScheme PK SK M R CT} (hcorr : CorrectWithError S 0)
    {m_real m_fake : M} (hne : m_real ≠ m_fake) :
    Game.advantage
      (deniabilityRealGame S m_fake (consistencyCheck S))
      (deniabilityFakeGame S m_real m_fake (consistencyCheck S)) = 1 :=
  advantage_consistencyCheck_eq_one_of_perfectCorrect
    ((perfectlyCorrect_iff_correctWithError_zero S).mpr hcorr) hne

/-- Any worst-case perfectly correct public-key scheme with at least two distinct messages cannot
be `ε`-sender-deniable for any `ε < 1`. -/
theorem not_senderDeniableWithError_of_perfectCorrect [Fintype R] [Nonempty R]
    {S : SenderDeniableScheme PK SK M R CT} (hcorr : PerfectlyCorrect S)
    {m_real m_fake : M} (hne : m_real ≠ m_fake) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ SenderDeniableWithError S ε := by
  classical
  intro hden
  have hle := hden m_real m_fake (consistencyCheck S)
  rw [advantage_consistencyCheck_eq_one_of_perfectCorrect hcorr hne] at hle
  exact not_le_of_gt hε hle

/-- Any public-key scheme with zero decryption error (`CorrectWithError S 0`) and at least two
distinct messages cannot be `ε`-sender-deniable for any `ε < 1`. -/
theorem not_senderDeniableWithError_of_correctWithError_zero
    [DecidableEq M] [Fintype R] [Nonempty R]
    {S : SenderDeniableScheme PK SK M R CT} (hcorr : CorrectWithError S 0)
    {m_real m_fake : M} (hne : m_real ≠ m_fake) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ SenderDeniableWithError S ε :=
  not_senderDeniableWithError_of_perfectCorrect
    ((perfectlyCorrect_iff_correctWithError_zero S).mpr hcorr) hne hε

end Framework

/-- Asymptotic family-level sender-deniability via `Game.Indistinguishable` for an admitted
adversary class `Admissible`. -/
@[expose] def SenderDeniable {PK SK M R CT : ℕ → Type*}
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] {Adversary : Type*}
    (S : ∀ n, SenderDeniableScheme (PK n) (SK n) (M n) (R n) (CT n))
    (m_real m_fake : ∀ n, M n)
    (D : Adversary → ∀ n, DeniabilityView (PK n) (M n) (R n) (CT n) → Game)
    (Admissible : Adversary → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => deniabilityRealGame (S n) (m_fake n) (D A n))
    (fun A n => deniabilityFakeGame (S n) (m_real n) (m_fake n) (D A n))
    Admissible

/-- Any family of worst-case perfectly correct public-key schemes with eventually distinct
messages `∀ᶠ n, m_real n ≠ m_fake n` cannot satisfy asymptotic `SenderDeniable` whenever
`consistencyCheck` is admissible. -/
theorem not_senderDeniable_of_perfectCorrect
    {PK SK M R CT : ℕ → Type*} [∀ n, DecidableEq (CT n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] {Adversary : Type*}
    {S : ∀ n, SenderDeniableScheme (PK n) (SK n) (M n) (R n) (CT n)}
    (hcorr : ∀ n, PerfectlyCorrect (S n))
    {m_real m_fake : ∀ n, M n} (hne : ∀ᶠ n in Filter.atTop, m_real n ≠ m_fake n)
    (D : Adversary → ∀ n, DeniabilityView (PK n) (M n) (R n) (CT n) → Game)
    (Admissible : Adversary → Prop)
    (hcheck : ∃ adv, Admissible adv ∧ ∀ n, D adv n = consistencyCheck (S n)) :
    ¬ SenderDeniable S m_real m_fake D Admissible := by
  intro hden
  obtain ⟨adv, hadm, hD⟩ := hcheck
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hne
  obtain ⟨N₂, hN₂⟩ := (negligible_iff _).mp (hden adv hadm) 0 1 zero_lt_one
  have hlt := hN₂ (max N₁ N₂) (le_max_right _ _)
  simp [hD (max N₁ N₂),
    advantage_consistencyCheck_eq_one_of_perfectCorrect (hcorr _) (hN₁ _ (le_max_left _ _))] at hlt

/-- Any family of public-key schemes with zero decryption error (`∀ n, CorrectWithError (S n) 0`)
and eventually distinct messages `∀ᶠ n, m_real n ≠ m_fake n` cannot satisfy asymptotic
`SenderDeniable` whenever `consistencyCheck` is admissible. -/
theorem not_senderDeniable_of_correctWithError_zero
    {PK SK M R CT : ℕ → Type*} [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (CT n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] {Adversary : Type*}
    {S : ∀ n, SenderDeniableScheme (PK n) (SK n) (M n) (R n) (CT n)}
    (hcorr : ∀ n, CorrectWithError (S n) 0)
    {m_real m_fake : ∀ n, M n} (hne : ∀ᶠ n in Filter.atTop, m_real n ≠ m_fake n)
    (D : Adversary → ∀ n, DeniabilityView (PK n) (M n) (R n) (CT n) → Game)
    (Admissible : Adversary → Prop)
    (hcheck : ∃ adv, Admissible adv ∧ ∀ n, D adv n = consistencyCheck (S n)) :
    ¬ SenderDeniable S m_real m_fake D Admissible :=
  not_senderDeniable_of_perfectCorrect
    (fun n => (perfectlyCorrect_iff_correctWithError_zero (S n)).mpr (hcorr n))
    hne D Admissible hcheck

/-! ### Negative attack witnesses: deterministic binding encryption and ElGamal -/

/-- Ciphertext record for the trivial binding encryption scheme `enc pk m r = ⟨m, r⟩`. -/
@[ext]
structure BindingCiphertext (M R : Type*) where
  /-- Plaintext exposed directly in the ciphertext. -/
  msg : M
  /-- Encryption coins stored directly in the ciphertext. -/
  rand : R
  deriving DecidableEq

/-- Trivial deterministic/binding scheme `enc _ m r = ⟨m, r⟩`, parameterized by an arbitrary
candidate faking algorithm `fakeFn`. -/
@[expose] noncomputable def deterministicBindingScheme (M R : Type*)
    (fakeFn : Unit → M → R → M → BindingCiphertext M R → PMF R) :
    SenderDeniableScheme Unit Unit M R (BindingCiphertext M R) where
  keyGen := PMF.pure ⟨(), ()⟩
  enc _ m r := ⟨m, r⟩
  dec _ ct := ct.msg
  fake := fakeFn

/-- `deterministicBindingScheme` has exact worst-case decryption correctness. -/
theorem deterministicBindingScheme_perfectlyCorrect (M R : Type*)
    (fakeFn : Unit → M → R → M → BindingCiphertext M R → PMF R) :
    PerfectlyCorrect (deterministicBindingScheme M R fakeFn) :=
  fun _ _ _ _ => rfl

/-- **Negative attack witness (binding encryption)**: for every `fakeFn` and `m_real ≠ m_fake`,
`deterministicBindingScheme` fails sender-deniability with `Game.advantage = 1`. -/
theorem deterministicBinding_advantage_eq_one {M R : Type*}
    [DecidableEq M] [DecidableEq R] [Fintype R] [Nonempty R]
    (fakeFn : Unit → M → R → M → BindingCiphertext M R → PMF R) {m_real m_fake : M}
    (hne : m_real ≠ m_fake) :
    let S := deterministicBindingScheme M R fakeFn
    Game.advantage (deniabilityRealGame S m_fake (consistencyCheck S))
      (deniabilityFakeGame S m_real m_fake (consistencyCheck S)) = 1 :=
  advantage_consistencyCheck_eq_one_of_perfectCorrect
    (deterministicBindingScheme_perfectlyCorrect M R fakeFn) hne

section ElGamalNegative

open Cslib.Crypto.Protocols.ElGamalMixnet

/-- ElGamal public-key encryption packaged as a `SenderDeniableScheme` with an arbitrary candidate
faking algorithm `fakeFn`. -/
@[expose] noncomputable def elGamalDeniableScheme (q : ℕ) {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) (keyDist : PMF (ZMod q))
    (fakeFn : G → G → ZMod q → G → Ciphertext G → PMF (ZMod q)) :
    SenderDeniableScheme G (ZMod q) G (ZMod q) (Ciphertext G) where
  keyGen := keyDist.map fun sk => ⟨sk • g, sk⟩
  enc pk m r := ElGamalMixnet.enc g pk m r
  dec := ElGamalMixnet.dec
  fake := fakeFn

/-- ElGamal has exact worst-case decryption correctness across all keys, plaintexts, and coins. -/
theorem elGamalDeniableScheme_perfectlyCorrect (q : ℕ) {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] (g : G) (keyDist : PMF (ZMod q))
    (fakeFn : G → G → ZMod q → G → Ciphertext G → PMF (ZMod q)) :
    PerfectlyCorrect (elGamalDeniableScheme q g keyDist fakeFn) := by
  intro kp hkp m r
  rw [elGamalDeniableScheme, PMF.mem_support_map_iff] at hkp
  obtain ⟨sk, -, rfl⟩ := hkp
  exact dec_enc g m sk r

/-- **Negative attack witness (ElGamal)**: ElGamal encryption fails sender-deniability with exact
`Game.advantage = 1` for every faking algorithm `fakeFn` and every `m_real ≠ m_fake`. -/
theorem elGamalDeniableScheme_deniability_advantage_eq_one (q : ℕ) [NeZero q] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (g : G) (keyDist : PMF (ZMod q))
    (fakeFn : G → G → ZMod q → G → Ciphertext G → PMF (ZMod q))
    {m_real m_fake : G} (hne : m_real ≠ m_fake) :
    let S := elGamalDeniableScheme q g keyDist fakeFn
    Game.advantage (deniabilityRealGame S m_fake (consistencyCheck S))
      (deniabilityFakeGame S m_real m_fake (consistencyCheck S)) = 1 :=
  advantage_consistencyCheck_eq_one_of_perfectCorrect
    (elGamalDeniableScheme_perfectlyCorrect q g keyDist fakeFn) hne

end ElGamalNegative

/-! ### Construction 1: CDNO translucent-set parity scheme -/

/-- A public-key translucent set over ambient universe `U` and witness space `W`: anyone with `pk`
can sample elements of `S` via `sampleS pk w`, while only the trapdoor holder `sk` can test
membership via `inSet sk u`. -/
structure TranslucentSet (PK SK U W : Type*) where
  /-- Key-pair generation sampling public sampling key `pk` and trapdoor test key `sk`. -/
  keyGen : PMF (KeyPair PK SK)
  /-- Public sampler mapping witness coins `w : W` into the translucent set `S`. -/
  sampleS : PK → W → U
  /-- Trapdoor membership predicate deciding whether `u ∈ S`. -/
  inSet : SK → U → Bool
  /-- Completeness: every sampled element `sampleS kp.pk w` passes `inSet kp.sk`. -/
  inSet_sampleS : ∀ kp ∈ keyGen.support, ∀ w : W, inSet kp.sk (sampleS kp.pk w) = true

namespace TranslucentSet

variable {PK SK U W : Type*}

/-- Distribution of a single translucent-set sample `sampleS pk w` for uniform `w : W`. -/
@[expose] noncomputable def sampleSDist [Fintype W] [Nonempty W]
    (TS : TranslucentSet PK SK U W) (pk : PK) : PMF U :=
  (PMF.uniformOfFintype W).map (TS.sampleS pk)

/-- False-positive probability that a uniform ambient element `u : U` passes `inSet kp.sk`. -/
@[expose] noncomputable def falsePositiveProb [Fintype U] [Nonempty U]
    (TS : TranslucentSet PK SK U W) (kp : KeyPair PK SK) : ℝ≥0 :=
  Game.succProbability ((PMF.uniformOfFintype U).map (TS.inSet kp.sk))

end TranslucentSet

/-- Explicit encryption coins for the `2 * n`-slot CDNO translucent-set parity scheme. -/
@[ext]
structure CDNOCoins (n : ℕ) (U W : Type*) where
  /-- Block index `j ∈ Fin n`, selecting `2 * j` (for `false`) or `2 * j + 1` (for `true`)
  translucent-set slots. -/
  block : Fin n
  /-- Secret permutation placing the `S`-slots among the `2 * n` ciphertext positions. -/
  perm : Equiv.Perm (Fin (2 * n))
  /-- Translucent-set witness coins for each position. -/
  witness : Fin (2 * n) → W
  /-- Ambient uniform elements for each position. -/
  ambient : Fin (2 * n) → U

namespace CDNOCoins

variable {n : ℕ} {U W : Type*}

/-- Equivalence between `CDNOCoins n U W` and its 4-tuple of fields. -/
@[expose] def equivProd :
    CDNOCoins n U W ≃
      Fin n × Equiv.Perm (Fin (2 * n)) × (Fin (2 * n) → W) × (Fin (2 * n) → U) where
  toFun r := (r.block, r.perm, r.witness, r.ambient)
  invFun
    | (j, π, w, u) => ⟨j, π, w, u⟩
  left_inv _ := rfl
  right_inv
    | (_, _, _, _) => rfl

/-- Finiteness of `CDNOCoins n U W` over finite `U` and `W`. -/
instance instFintype [Fintype U] [Fintype W] : Fintype (CDNOCoins n U W) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Nonemptiness of `CDNOCoins n U W` when `n ≠ 0` and `U`, `W` are nonempty. -/
instance instNonempty [NeZero n] [Nonempty U] [Nonempty W] : Nonempty (CDNOCoins n U W) :=
  ⟨⟨⟨0, NeZero.pos n⟩, Equiv.refl _, fun _ => Classical.arbitrary W,
    fun _ => Classical.arbitrary U⟩⟩

end CDNOCoins

/-- Number of translucent-set slots used to encrypt bit `b` at block index `j : Fin n`:
`2 * j.val` for `false` (even) and `2 * j.val + 1` for `true` (odd). -/
@[expose] def cdnoSlotCount (b : Bool) {n : ℕ} (j : Fin n) : ℕ :=
  if b then 2 * j.val + 1 else 2 * j.val

/-- Slot count for `false` is `2 * j.val`. -/
@[simp, scoped grind =]
theorem cdnoSlotCount_false {n : ℕ} (j : Fin n) : cdnoSlotCount false j = 2 * j.val := rfl

/-- Slot count for `true` is `2 * j.val + 1`. -/
@[simp, scoped grind =]
theorem cdnoSlotCount_true {n : ℕ} (j : Fin n) : cdnoSlotCount true j = 2 * j.val + 1 := rfl

/-- Every slot count lies strictly below `2 * n`. -/
theorem cdnoSlotCount_lt {n : ℕ} (b : Bool) (j : Fin n) : cdnoSlotCount b j < 2 * n := by
  cases b <;> simp only [cdnoSlotCount_false, cdnoSlotCount_true] <;> omega

scoped grind_pattern cdnoSlotCount_lt => cdnoSlotCount b j

/-- The parity of `cdnoSlotCount b j` recovers `b`. -/
@[simp]
theorem decide_cdnoSlotCount_mod_two {n : ℕ} (b : Bool) (j : Fin n) :
    decide (cdnoSlotCount b j % 2 = 1) = b := by
  cases b
  · exact decide_eq_false (by simp only [cdnoSlotCount_false]; omega)
  · exact decide_eq_true (by simp only [cdnoSlotCount_true]; omega)

/-- Encryption function of the `2 * n`-slot CDNO translucent-set parity scheme: places `S`-elements
at the first `cdnoSlotCount b r.block` permuted slots and ambient elements elsewhere. -/
@[expose] def cdnoEnc {PK SK U W : Type*} (TS : TranslucentSet PK SK U W) (n : ℕ)
    (pk : PK) (b : Bool) (r : CDNOCoins n U W) : Fin (2 * n) → U :=
  fun i =>
    if (r.perm.symm i).val < cdnoSlotCount b r.block then TS.sampleS pk (r.witness i)
    else r.ambient i

/-- Decryption function of the CDNO translucent-set parity scheme: counts slots passing `inSet sk`
and outputs their parity. -/
@[expose] def cdnoDec {PK SK U W : Type*} (TS : TranslucentSet PK SK U W) (n : ℕ)
    (sk : SK) (ct : Fin (2 * n) → U) : Bool :=
  decide (((Finset.univ.filter fun i : Fin (2 * n) => TS.inSet sk (ct i) = true).card) % 2 = 1)

/-- Faking algorithm of the CDNO translucent-set parity scheme: drops the last `S`-slot into the
ambient array (while resampling its unused witness coin) to flip the parity count by `1`, falling
back on the `block = 0` boundary event (probability `1 / n`) when faking `false` as `true`. -/
@[expose] noncomputable def cdnoFake {U W : Type*} [Fintype W] [Nonempty W]
    (n : ℕ) (b_real : Bool) (r_real : CDNOCoins n U W) (b_fake : Bool)
    (ct : Fin (2 * n) → U) : PMF (CDNOCoins n U W) :=
  match b_real, b_fake with
  | false, false => PMF.pure r_real
  | true, true => PMF.pure r_real
  | true, false =>
    let idx : Fin (2 * n) := r_real.perm ⟨2 * r_real.block.val, by omega⟩
    (PMF.uniformOfFintype W).map fun w_fresh =>
      ⟨r_real.block, r_real.perm,
        Function.update r_real.witness idx w_fresh,
        Function.update r_real.ambient idx (ct idx)⟩
  | false, true =>
    if h : 0 < r_real.block.val then
      let j' : Fin n := ⟨r_real.block.val - 1, by omega⟩
      let idx : Fin (2 * n) := r_real.perm ⟨2 * r_real.block.val - 1, by omega⟩
      (PMF.uniformOfFintype W).map fun w_fresh =>
        ⟨j', r_real.perm,
          Function.update r_real.witness idx w_fresh,
          Function.update r_real.ambient idx (ct idx)⟩
    else
      PMF.pure r_real

/-- The `2 * n`-slot CDNO translucent-set parity bit-encryption scheme packaged as a
`SenderDeniableScheme`. -/
@[expose] noncomputable def cdnoScheme {PK SK U W : Type*} [Fintype W] [Nonempty W]
    (TS : TranslucentSet PK SK U W) (n : ℕ) :
    SenderDeniableScheme PK SK Bool (CDNOCoins n U W) (Fin (2 * n) → U) where
  keyGen := TS.keyGen
  enc := cdnoEnc TS n
  dec := cdnoDec TS n
  fake _ := cdnoFake n

section CDNOAlgebra

variable {PK SK U W : Type*}

/-- Number of indices in `Fin (2 * n)` whose permuted rank lies below `k ≤ 2 * n`. -/
private lemma card_filter_perm_symm_lt {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {k : ℕ}
    (hk : k ≤ 2 * n) :
    (Finset.univ.filter fun i : Fin (2 * n) => (π.symm i).val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin (2 * n) => (π.symm i).val < k).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi => ⟨(π.symm i).val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact π.symm.injective (Fin.ext (congrArg (Fin.val (n := k)) h))
    · intro m _
      refine ⟨π ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp⟩, by simp⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using hbij

/-- When no ambient element hits `S`, CDNO parity decryption recovers `b` exactly. -/
private lemma cdnoDec_cdnoEnc_of_no_falsePositive (TS : TranslucentSet PK SK U W) {n : ℕ}
    {kp : KeyPair PK SK} (hkp : kp ∈ TS.keyGen.support) (b : Bool) (r : CDNOCoins n U W)
    (hno : ∀ i : Fin (2 * n), TS.inSet kp.sk (r.ambient i) = false) :
    cdnoDec TS n kp.sk (cdnoEnc TS n kp.pk b r) = b := by
  have hfilt : (Finset.univ.filter fun i : Fin (2 * n) =>
        TS.inSet kp.sk (cdnoEnc TS n kp.pk b r i) = true) =
      Finset.univ.filter fun i : Fin (2 * n) => (r.perm.symm i).val < cdnoSlotCount b r.block := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [cdnoEnc]
    split_ifs with h
    · simp [h, TS.inSet_sampleS kp hkp (r.witness i)]
    · simp [h, hno i]
  rw [cdnoDec, hfilt, card_filter_perm_symm_lt r.perm (le_of_lt (cdnoSlotCount_lt b r.block)),
    decide_cdnoSlotCount_mod_two]

/-- **CDNO ciphertext consistency under last-slot drop**: whenever
`cdnoSlotCount b₁ r.block = cdnoSlotCount b₂ j₂ + 1`, moving the last `S`-slot into `ambient` and
resampling its unused witness reproduces the exact same ciphertext. -/
theorem cdnoEnc_dropLastSlot (TS : TranslucentSet PK SK U W) {n : ℕ} (pk : PK)
    (b₁ b₂ : Bool) (r : CDNOCoins n U W) (j₂ : Fin n) (w_fresh : W)
    (hstep : cdnoSlotCount b₁ r.block = cdnoSlotCount b₂ j₂ + 1) :
    let ct := cdnoEnc TS n pk b₁ r
    let idx : Fin (2 * n) := r.perm ⟨cdnoSlotCount b₂ j₂, cdnoSlotCount_lt b₂ j₂⟩
    cdnoEnc TS n pk b₂
      ⟨j₂, r.perm, Function.update r.witness idx w_fresh,
        Function.update r.ambient idx (ct idx)⟩ = ct := by
  funext i
  dsimp only [cdnoEnc]
  set idx : Fin (2 * n) := r.perm ⟨cdnoSlotCount b₂ j₂, cdnoSlotCount_lt b₂ j₂⟩
  by_cases hi : i = idx
  · subst hi
    simp only [idx, Equiv.symm_apply_apply, lt_self_iff_false, ↓reduceIte, Function.update_self,
      hstep, Nat.lt_add_one]
  · have hrank : (r.perm.symm i).val ≠ cdnoSlotCount b₂ j₂ := fun h =>
      hi (r.perm.symm.injective (Fin.ext (by simp [idx, h])))
    simp only [Function.update_of_ne hi, hstep]
    split_ifs <;> first | rfl | omega

/-- Single-slot embedding view for `(pk, b_fake, j, π, w, u)` and injected element `x : U` at
position `idx = π ⟨cdnoSlotCount b_fake j, ...⟩`. -/
private def cdnoSingleSlotView (TS : TranslucentSet PK SK U W) {n : ℕ}
    (pk : PK) (b_fake : Bool) (j : Fin n) (π : Equiv.Perm (Fin (2 * n)))
    (w : Fin (2 * n) → W) (u : Fin (2 * n) → U) (x : U) :
    DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) :=
  let idx : Fin (2 * n) := π ⟨cdnoSlotCount b_fake j, cdnoSlotCount_lt b_fake j⟩
  let r : CDNOCoins n U W := ⟨j, π, w, Function.update u idx x⟩
  ⟨pk, b_fake, r, cdnoEnc TS n pk b_fake r⟩

open scoped ENNReal in
/-- Union bound on the probability that any of `2 * n` uniform ambient elements lands in `S`. -/
private lemma toOuterMeasure_exists_inSet_le [Fintype U] [Nonempty U]
    (TS : TranslucentSet PK SK U W) (n : ℕ) (kp : KeyPair PK SK) :
    (PMF.uniformOfFintype (Fin (2 * n) → U)).toOuterMeasure
        {u | ∃ i : Fin (2 * n), TS.inSet kp.sk (u i) = true} ≤
      ((2 * n : ℝ≥0) * TS.falsePositiveProb kp : ℝ≥0∞) := by
  have hunion : {u : Fin (2 * n) → U | ∃ i : Fin (2 * n), TS.inSet kp.sk (u i) = true} =
      ⋃ i : Fin (2 * n), {u : Fin (2 * n) → U | TS.inSet kp.sk (u i) = true} := by
    ext u
    simp
  rw [hunion]
  calc (PMF.uniformOfFintype (Fin (2 * n) → U)).toOuterMeasure
          (⋃ i : Fin (2 * n), {u | TS.inSet kp.sk (u i) = true})
      ≤ ∑ i : Fin (2 * n), (PMF.uniformOfFintype (Fin (2 * n) → U)).toOuterMeasure
          {u | TS.inSet kp.sk (u i) = true} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin (2 * n), (TS.falsePositiveProb kp : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have heval := Probability.PMF.uniformOfFintype_pi_map_eval
          (ι := Fin (2 * n)) (π := fun _ => U) i
        have hpre : (PMF.uniformOfFintype (Fin (2 * n) → U)).toOuterMeasure
            {u | TS.inSet kp.sk (u i) = true} =
            (PMF.uniformOfFintype U).toOuterMeasure {x | TS.inSet kp.sk x = true} := by
          rw [← heval, PMF.toOuterMeasure_map_apply]
          rfl
        rw [hpre, TranslucentSet.falsePositiveProb, Game.succProbability_map_eq_toOuterMeasure,
          ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
    _ = ((2 * n : ℝ≥0) * TS.falsePositiveProb kp : ℝ≥0∞) := by
        simp [Finset.sum_const, nsmul_eq_mul, ENNReal.coe_mul]

end CDNOAlgebra

section CDNOProofs

variable {PK SK U W : Type*} [Fintype U] [Nonempty U] [Fintype W] [Nonempty W]

/-- Expand a uniform draw over `CDNOCoins n U W` into four independent uniform draws. -/
private theorem uniform_cdnoCoins_bind {n : ℕ} [NeZero n] {α : Type*}
    (f : CDNOCoins n U W → PMF α) :
    (PMF.uniformOfFintype (CDNOCoins n U W)).bind f =
      (PMF.uniformOfFintype (Fin n)).bind fun j =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * n)))).bind fun π =>
          (PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
            (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
              f ⟨j, π, w, u⟩ := by
  relabel_uniform CDNOCoins.equivProd

/-- **CDNO decryption correctness**: if every generated trapdoor has false-positive probability at
most `δ` on uniform ambient elements, the `2 * n`-slot CDNO parity scheme has decryption error at
most `(2 * n) * δ`. -/
theorem cdnoScheme_correctWithError (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    {δ : ℝ≥0} (hδ : ∀ kp ∈ TS.keyGen.support, TS.falsePositiveProb kp ≤ δ) :
    CorrectWithError (cdnoScheme TS n) ((2 * n : ℝ≥0) * δ) := by
  intro kp hkp b
  rw [decryptionErrorGame, cdnoScheme]
  dsimp only
  rw [← PMF.bind_pure_comp, uniform_cdnoCoins_bind]
  refine Game.succProbability_bind_le_of_support _ _ fun j _ =>
    Game.succProbability_bind_le_of_support _ _ fun π _ =>
      Game.succProbability_bind_le_of_support _ _ fun w _ => ?_
  change Game.succProbability
    ((PMF.uniformOfFintype (Fin (2 * n) → U)).bind
      (PMF.pure ∘ fun u =>
        decide (cdnoDec TS n kp.sk (cdnoEnc TS n kp.pk b ⟨j, π, w, u⟩) ≠ b))) ≤ _
  rw [PMF.bind_pure_comp, Game.succProbability_map_le_iff_toOuterMeasure_le]
  have hsub : {u : Fin (2 * n) → U |
        decide (cdnoDec TS n kp.sk (cdnoEnc TS n kp.pk b ⟨j, π, w, u⟩) ≠ b) = true} ⊆
      {u : Fin (2 * n) → U | ∃ i : Fin (2 * n), TS.inSet kp.sk (u i) = true} := by
    intro u hu
    by_contra hnone
    simp only [Set.mem_ofPred_eq, not_exists] at hnone
    exact of_decide_eq_true hu
      (cdnoDec_cdnoEnc_of_no_falsePositive TS hkp b ⟨j, π, w, u⟩ fun i =>
        Bool.eq_false_iff.mpr (hnone i))
  calc (PMF.uniformOfFintype (Fin (2 * n) → U)).toOuterMeasure _
      ≤ (PMF.uniformOfFintype (Fin (2 * n) → U)).toOuterMeasure
          {u | ∃ i : Fin (2 * n), TS.inSet kp.sk (u i) = true} :=
        MeasureTheory.measure_mono hsub
    _ ≤ (((2 * n : ℝ≥0) * TS.falsePositiveProb kp : ℝ≥0) : ENNReal) := by
        simpa only [ENNReal.coe_mul] using toOuterMeasure_exists_inSet_le TS n kp
    _ ≤ (((2 * n : ℝ≥0) * δ : ℝ≥0) : ENNReal) := by
        exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (hδ kp hkp) zero_le)

/-- Involution swapping the witness at `idx` with an independent fresh witness `w_fresh`. -/
private def swapWitnessAt {n : ℕ} (idx : Fin (2 * n)) :
    ((Fin (2 * n) → W) × W) ≃ ((Fin (2 * n) → W) × W) where
  toFun
    | (w, w') => (Function.update w idx w', w idx)
  invFun
    | (w, w') => (Function.update w idx w', w idx)
  left_inv
    | (w, w') => by simp [Function.update_idem, Function.update_eq_self]
  right_inv
    | (w, w') => by simp [Function.update_idem, Function.update_eq_self]

/-- Resampling witness coordinate `idx` separates `Function.update w idx w_fresh` from `w idx`. -/
private lemma uniform_swapWitnessAt_bind {n : ℕ} {α : Type*} (idx : Fin (2 * n))
    (F : (Fin (2 * n) → W) → W → PMF α) :
    ((PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
      (PMF.uniformOfFintype W).bind fun w_fresh =>
        F (Function.update w idx w_fresh) (w idx)) =
    ((PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
      (PMF.uniformOfFintype W).bind fun w_old => F w w_old) := by
  have hpair (G : (Fin (2 * n) → W) × W → PMF α) :
      ((PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
        (PMF.uniformOfFintype W).bind fun w' => G (w, w')) =
      (PMF.uniformOfFintype ((Fin (2 * n) → W) × W)).bind G := by
    rw [← Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
  exact (hpair (fun p => Function.uncurry F (swapWitnessAt idx p))).trans <|
    (Probability.PMF.uniformOfFintype_bind_equiv (swapWitnessAt idx) (Function.uncurry F)).trans
      (hpair (Function.uncurry F)).symm

/-- Cyclic predecessor permutation on `Fin n` sending `j > 0` to `j - 1` and `0` to `n - 1`. -/
private def shiftPred {n : ℕ} [NeZero n] : Fin n ≃ Fin n where
  toFun j :=
    if h : 0 < j.val then ⟨j.val - 1, by omega⟩
    else ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  invFun j :=
    if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else ⟨0, NeZero.pos n⟩
  left_inv j := by
    apply Fin.ext
    by_cases h : 0 < j.val
    · simp [h, show j.val - 1 + 1 < n by omega]
      omega
    · simp [h, show ¬ n - 1 + 1 < n by omega]
      omega
  right_inv j := by
    apply Fin.ext
    by_cases h : j.val + 1 < n
    · simp [h]
    · simp [h]
      omega

/-- Two uniform `Fin n` mixtures agreeing on every positive index `0 < j.val` differ by at most
`(n : ℝ≥0)⁻¹`. -/
private lemma advantage_bind_fin_of_pos_eq {n : ℕ} [NeZero n] (f g : Fin n → Game)
    (hpos : ∀ j : Fin n, 0 < j.val → f j = g j) :
    Game.advantage ((PMF.uniformOfFintype (Fin n)).bind f)
      ((PMF.uniformOfFintype (Fin n)).bind g) ≤ (n : ℝ≥0)⁻¹ := by
  have hagree : ∀ j : Fin n, j ∉ ({⟨0, NeZero.pos n⟩} : Finset (Fin n)) → f j = g j := fun j hj =>
    hpos j (Nat.pos_of_ne_zero fun h => hj (Finset.mem_singleton.mpr (Fin.ext h)))
  simpa only [Finset.card_singleton, Nat.cast_one, Fintype.card_fin, one_div] using
    Game.advantage_bind_uniformOfFintype_of_notMem_le ({⟨0, NeZero.pos n⟩} : Finset (Fin n))
      f g hagree

/-- Fixed-`(kp, j)` real-world continuation of `cdnoScheme`. -/
private noncomputable def cdnoRealAtBlock (TS : TranslucentSet PK SK U W) (n : ℕ)
    (pk : PK) (b_fake : Bool) (j : Fin n)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * n)))).bind fun π =>
    (PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
      (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
        D ⟨pk, b_fake, ⟨j, π, w, u⟩, cdnoEnc TS n pk b_fake ⟨j, π, w, u⟩⟩

/-- Fixed-`(kp, j)` continuation injecting `x ← μ` at `idx = π (cdnoSlotCount b_fake j)`. -/
private noncomputable def cdnoInjectAtBlock (TS : TranslucentSet PK SK U W) (n : ℕ)
    (pk : PK) (b_fake : Bool) (j : Fin n) (μ : PMF U)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) : Game :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * n)))).bind fun π =>
    (PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
      (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
        μ.bind fun x => D (cdnoSingleSlotView TS pk b_fake j π w u x)

/-- Injecting a uniform ambient element at a single slot reproduces `cdnoRealAtBlock`. -/
private lemma cdnoInjectAtBlock_uniform_eq_real (TS : TranslucentSet PK SK U W) (n : ℕ)
    (pk : PK) (b_fake : Bool) (j : Fin n)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    cdnoInjectAtBlock TS n pk b_fake j (PMF.uniformOfFintype U) D =
      cdnoRealAtBlock TS n pk b_fake j D := by
  refine congrArg (PMF.bind _) (funext fun π => congrArg (PMF.bind _) (funext fun w => ?_))
  exact Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => π ⟨cdnoSlotCount b_fake j, cdnoSlotCount_lt b_fake j⟩) (fun _ _ => rfl)
    (fun u => D ⟨pk, b_fake, ⟨j, π, w, u⟩, cdnoEnc TS n pk b_fake ⟨j, π, w, u⟩⟩)

/-- Shared last-slot drop and witness-resampling rewrite turning a faked `(w, u, w_fresh)` block
into an independent `TS.sampleSDist pk` injection. -/
private lemma cdnoDrop_eq_injectSampleS (TS : TranslucentSet PK SK U W) {n : ℕ}
    (pk : PK) (b_real b_fake : Bool) (j j' : Fin n) (π : Equiv.Perm (Fin (2 * n)))
    (hstep : cdnoSlotCount b_real j = cdnoSlotCount b_fake j' + 1)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    let idx : Fin (2 * n) := π ⟨cdnoSlotCount b_fake j', cdnoSlotCount_lt b_fake j'⟩
    ((PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
      (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
        let ct := cdnoEnc TS n pk b_real ⟨j, π, w, u⟩
        (PMF.uniformOfFintype W).bind fun w_fresh =>
          D ⟨pk, b_fake, ⟨j', π, Function.update w idx w_fresh, Function.update u idx (ct idx)⟩,
            ct⟩) =
    ((PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
      (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
        (TS.sampleSDist pk).bind fun x => D (cdnoSingleSlotView TS pk b_fake j' π w u x)) := by
  intro idx
  have hdrop (w : Fin (2 * n) → W) (u : Fin (2 * n) → U) (w_fresh : W) :
      D ⟨pk, b_fake, ⟨j', π, Function.update w idx w_fresh,
        Function.update u idx (cdnoEnc TS n pk b_real ⟨j, π, w, u⟩ idx)⟩,
        cdnoEnc TS n pk b_real ⟨j, π, w, u⟩⟩ =
      D (cdnoSingleSlotView TS pk b_fake j' π (Function.update w idx w_fresh) u
        (TS.sampleS pk (w idx))) := by
    have hct := cdnoEnc_dropLastSlot TS pk b_real b_fake ⟨j, π, w, u⟩ j' w_fresh hstep
    have hval : cdnoEnc TS n pk b_real ⟨j, π, w, u⟩ idx = TS.sampleS pk (w idx) := by
      simp [cdnoEnc, idx, hstep]
    dsimp only [cdnoSingleSlotView]
    have hct' : cdnoEnc TS n pk b_fake
        ⟨j', π, Function.update w idx w_fresh, Function.update u idx (TS.sampleS pk (w idx))⟩ =
        cdnoEnc TS n pk b_real ⟨j, π, w, u⟩ := by
      simpa only [hval, idx] using hct
    rw [hval, ← hct']
  simp only [hdrop, TranslucentSet.sampleSDist, pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (Fin (2 * n) → U))
  pmf_swap with u
  exact uniform_swapWitnessAt_bind idx
    (fun w w_old => D (cdnoSingleSlotView TS pk b_fake j' π w u (TS.sampleS pk w_old)))

/-- Fixed-`(kp, j)` fallback branch when `b_real = false`, `b_fake = true`, and `j = 0`. -/
private noncomputable def cdnoZeroFallback (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (pk : PK)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) : Game :=
  let j₀ : Fin n := ⟨0, NeZero.pos n⟩
  (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * n)))).bind fun π =>
    (PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
      (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
        D ⟨pk, true, ⟨j₀, π, w, u⟩, cdnoEnc TS n pk false ⟨j₀, π, w, u⟩⟩

/-- **CDNO count-shift hybrid game**: agrees with `deniabilityRealGame` when `b_real = b_fake` or
`(b_real = true ∧ b_fake = false)`, and for `(b_real = false ∧ b_fake = true)` shifts nonzero block
indices `j ↦ j - 1` while keeping the `j = 0` fallback branch of `deniabilityFakeGame` (replacing
the single hidden `S`-element by an independent uniform ambient element). -/
@[expose] noncomputable def cdnoHybridGame (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (b_real b_fake : Bool)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) : Game :=
  match b_real, b_fake with
  | false, true =>
    TS.keyGen.bind fun kp =>
      (PMF.uniformOfFintype (CDNOCoins n U W)).bind fun r =>
        if h : 0 < r.block.val then
          let r' : CDNOCoins n U W := ⟨⟨r.block.val - 1, by omega⟩, r.perm, r.witness, r.ambient⟩
          D ⟨kp.pk, true, r', cdnoEnc TS n kp.pk true r'⟩
        else
          D ⟨kp.pk, true, r, cdnoEnc TS n kp.pk false r⟩
  | _, _ => deniabilityRealGame (cdnoScheme TS n) b_fake D

/-- Unfolding `cdnoHybridGame` on `(false, true)` by `kp` and block index `j`. -/
private lemma cdnoHybridGame_false_true_eq (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    cdnoHybridGame TS n false true D =
      TS.keyGen.bind fun kp =>
        (PMF.uniformOfFintype (Fin n)).bind fun j =>
          if h : 0 < j.val then
            cdnoRealAtBlock TS n kp.pk true ⟨j.val - 1, by omega⟩ D
          else
            cdnoZeroFallback TS n kp.pk D := by
  rw [cdnoHybridGame]
  refine congrArg (PMF.bind _) (funext fun kp => ?_)
  rw [uniform_cdnoCoins_bind]
  refine congrArg (PMF.bind _) (funext fun j => ?_)
  by_cases hpos : 0 < j.val
  · simp only [hpos, ↓reduceDIte, cdnoRealAtBlock]
  · have hj0 : j = ⟨0, NeZero.pos n⟩ := Fin.ext (by dsimp only; omega)
    subst hj0
    simp only [hpos, ↓reduceDIte, cdnoZeroFallback]

/-- Unfolding `deniabilityRealGame` of `cdnoScheme` by `kp` and block index `j`. -/
private lemma deniabilityRealGame_cdno_eq (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (b_fake : Bool)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    deniabilityRealGame (cdnoScheme TS n) b_fake D =
      TS.keyGen.bind fun kp =>
        (PMF.uniformOfFintype (Fin n)).bind fun j => cdnoRealAtBlock TS n kp.pk b_fake j D := by
  rw [deniabilityRealGame, deniabilityRealView, cdnoScheme]
  simp only [pmf_norm]
  exact congrArg (PMF.bind _) (funext fun _ => uniform_cdnoCoins_bind _)

/-- On equal messages `b_real = b_fake`, `deniabilityFakeGame` equals `deniabilityRealGame`. -/
private lemma deniabilityFakeGame_cdno_diag (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (b : Bool) (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    deniabilityFakeGame (cdnoScheme TS n) b b D = deniabilityRealGame (cdnoScheme TS n) b D := by
  cases b <;>
    simp only [deniabilityFakeGame, deniabilityFakeView, deniabilityRealGame, deniabilityRealView,
      cdnoScheme, cdnoFake, pmf_norm]

/-- **CDNO exact `1 / n` count-shift bound (unconditional)**: for every translucent set `TS`,
every `n ≥ 1`, every pair of bits `(b_real, b_fake)`, and every computationally unbounded coercer
`D`, the real game and `cdnoHybridGame` have `Game.advantage ≤ (n : ℝ≥0)⁻¹`. -/
theorem cdnoScheme_hybrid_advantage_le (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (b_real b_fake : Bool)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    Game.advantage
      (deniabilityRealGame (cdnoScheme TS n) b_fake D)
      (cdnoHybridGame TS n b_real b_fake D) ≤ (n : ℝ≥0)⁻¹ := by
  cases b_real <;> cases b_fake
  · simp [cdnoHybridGame]
  · rw [deniabilityRealGame_cdno_eq, cdnoHybridGame_false_true_eq]
    refine Game.advantage_bind_le_nnreal TS.keyGen _ _ fun kp => ?_
    rw [← Probability.PMF.uniformOfFintype_bind_equiv (shiftPred (n := n))]
    refine advantage_bind_fin_of_pos_eq _ _ fun j hpos => ?_
    simp only [shiftPred, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
  · simp [cdnoHybridGame]
  · simp [cdnoHybridGame]

/-- Unfolding `deniabilityFakeGame` for `b_real = true, b_fake = false` into `cdnoInjectAtBlock`
with `TS.sampleSDist kp.pk`. -/
private lemma deniabilityFakeGame_cdno_true_false_eq (TS : TranslucentSet PK SK U W)
    (n : ℕ) [NeZero n]
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    deniabilityFakeGame (cdnoScheme TS n) true false D =
      TS.keyGen.bind fun kp =>
        (PMF.uniformOfFintype (Fin n)).bind fun j =>
          cdnoInjectAtBlock TS n kp.pk false j (TS.sampleSDist kp.pk) D := by
  rw [deniabilityFakeGame, deniabilityFakeView, cdnoScheme]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun kp => ?_)
  rw [uniform_cdnoCoins_bind]
  refine congrArg (PMF.bind _) (funext fun j => congrArg (PMF.bind _) (funext fun π => ?_))
  simp only [cdnoFake, pmf_norm]
  exact cdnoDrop_eq_injectSampleS TS kp.pk true false j j π rfl D

/-- Unfolding `deniabilityFakeGame` for `b_real = false, b_fake = true` into block-wise
`cdnoInjectAtBlock` (for `0 < j.val`) and `cdnoZeroFallback` (for `j.val = 0`). -/
private lemma deniabilityFakeGame_cdno_false_true_eq (TS : TranslucentSet PK SK U W)
    (n : ℕ) [NeZero n]
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    deniabilityFakeGame (cdnoScheme TS n) false true D =
      TS.keyGen.bind fun kp =>
        (PMF.uniformOfFintype (Fin n)).bind fun j =>
          if h : 0 < j.val then
            cdnoInjectAtBlock TS n kp.pk true ⟨j.val - 1, by omega⟩ (TS.sampleSDist kp.pk) D
          else
            cdnoZeroFallback TS n kp.pk D := by
  rw [deniabilityFakeGame, deniabilityFakeView, cdnoScheme]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun kp => ?_)
  rw [uniform_cdnoCoins_bind]
  refine congrArg (PMF.bind _) (funext fun j => ?_)
  by_cases hpos : 0 < j.val
  · simp only [hpos, ↓reduceDIte]
    refine congrArg (PMF.bind _) (funext fun π => ?_)
    let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hslot : cdnoSlotCount false j = cdnoSlotCount true j' + 1 := by
      simp only [cdnoSlotCount_false, cdnoSlotCount_true, j']
      omega
    have hidx : (⟨2 * j.val - 1, by omega⟩ : Fin (2 * n)) =
        ⟨cdnoSlotCount true j', cdnoSlotCount_lt true j'⟩ :=
      Fin.ext (by simp only [cdnoSlotCount_true, j']; omega)
    simp only [cdnoFake, hpos, ↓reduceDIte, pmf_norm, hidx]
    exact cdnoDrop_eq_injectSampleS TS kp.pk false true j j' π hslot D
  · have hj0 : j = ⟨0, NeZero.pos n⟩ := Fin.ext (by dsimp only; omega)
    subst hj0
    simp only [hpos, ↓reduceDIte, cdnoZeroFallback, cdnoFake, pmf_norm]

/-- **Unconditional CDNO triangle-inequality decomposition**: for every translucent set `TS`,
`n ≥ 1`, bits `(b_real, b_fake)`, and coercer `D`, the real-vs-fake sender-deniability advantage is
bounded by `(n : ℝ≥0)⁻¹` plus the single-slot hybrid-vs-fake translucency advantage. -/
theorem cdnoScheme_advantage_le_inv_add_hybrid (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (b_real b_fake : Bool)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    Game.advantage
      (deniabilityRealGame (cdnoScheme TS n) b_fake D)
      (deniabilityFakeGame (cdnoScheme TS n) b_real b_fake D) ≤
    (n : ℝ≥0)⁻¹ +
      Game.advantage
        (cdnoHybridGame TS n b_real b_fake D)
        (deniabilityFakeGame (cdnoScheme TS n) b_real b_fake D) :=
  (Game.advantage_triangle _ (cdnoHybridGame TS n b_real b_fake D) _).trans
    (add_le_add (cdnoScheme_hybrid_advantage_le TS n b_real b_fake D) le_rfl)

/-- Single-slot translucency challenge game for a public-key distinguisher `T : PK → U → Game`
receiving `kp.pk` and either a uniform element of `U` (`inS = false`) or a sample from
`TS.sampleSDist kp.pk` (`inS = true`). -/
@[expose] noncomputable def translucentChallengeGame (TS : TranslucentSet PK SK U W)
    (inS : Bool) (T : PK → U → Game) : Game :=
  TS.keyGen.bind fun kp =>
    (if inS then TS.sampleSDist kp.pk else PMF.uniformOfFintype U).bind (T kp.pk)

/-- Explicit single-slot black-box distinguisher turning a coercer `D` on `cdnoScheme TS n` into a
public-key translucency test `(pk, x) ↦ Game` (using no secret key): embeds `x` into the dropped
slot of freshly sampled `CDNOCoins` when `b_real ≠ b_fake`. -/
@[expose] noncomputable def cdnoSlotDistinguisher (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (b_real b_fake : Bool)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    PK → U → Game :=
  fun pk x =>
    (PMF.uniformOfFintype (CDNOCoins n U W)).bind fun r =>
      match b_real, b_fake with
      | false, true =>
        if h : 0 < r.block.val then
          let j' : Fin n := ⟨r.block.val - 1, by omega⟩
          let idx : Fin (2 * n) := r.perm ⟨cdnoSlotCount true j', cdnoSlotCount_lt true j'⟩
          let r' : CDNOCoins n U W := ⟨j', r.perm, r.witness, Function.update r.ambient idx x⟩
          D ⟨pk, true, r', cdnoEnc TS n pk true r'⟩
        else
          D ⟨pk, true, r, cdnoEnc TS n pk false r⟩
      | true, false =>
        let idx : Fin (2 * n) :=
          r.perm ⟨cdnoSlotCount false r.block, cdnoSlotCount_lt false r.block⟩
        let r' : CDNOCoins n U W :=
          ⟨r.block, r.perm, r.witness, Function.update r.ambient idx x⟩
        D ⟨pk, false, r', cdnoEnc TS n pk false r'⟩
      | _, _ =>
        D ⟨pk, b_fake, r, cdnoEnc TS n pk b_fake r⟩

/-- Pulling an independent challenge draw `μ` inside `cdnoSlotDistinguisher` matches the
block-wise `cdnoInjectAtBlock` representation. -/
private lemma bind_cdnoSlotDistinguisher_eq (TS : TranslucentSet PK SK U W) (n : ℕ) [NeZero n]
    (pk : PK) (b_real b_fake : Bool) (μ : PMF U)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    μ.bind (cdnoSlotDistinguisher TS n b_real b_fake D pk) =
      match b_real, b_fake with
      | false, true =>
        (PMF.uniformOfFintype (Fin n)).bind fun j =>
          if h : 0 < j.val then
            cdnoInjectAtBlock TS n pk true ⟨j.val - 1, by omega⟩ μ D
          else
            cdnoZeroFallback TS n pk D
      | true, false =>
        (PMF.uniformOfFintype (Fin n)).bind fun j =>
          cdnoInjectAtBlock TS n pk false j μ D
      | _, _ =>
        (PMF.uniformOfFintype (Fin n)).bind fun j => cdnoRealAtBlock TS n pk b_fake j D := by
  have hunf (x : U) :
      cdnoSlotDistinguisher TS n b_real b_fake D pk x =
        (PMF.uniformOfFintype (Fin n)).bind fun j =>
          match b_real, b_fake with
          | false, true =>
            if h : 0 < j.val then
              (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * n)))).bind fun π =>
                (PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
                  (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
                    D (cdnoSingleSlotView TS pk true ⟨j.val - 1, by omega⟩ π w u x)
            else
              cdnoZeroFallback TS n pk D
          | true, false =>
            (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * n)))).bind fun π =>
              (PMF.uniformOfFintype (Fin (2 * n) → W)).bind fun w =>
                (PMF.uniformOfFintype (Fin (2 * n) → U)).bind fun u =>
                  D (cdnoSingleSlotView TS pk false j π w u x)
          | _, _ => cdnoRealAtBlock TS n pk b_fake j D := by
    rw [cdnoSlotDistinguisher, uniform_cdnoCoins_bind]
    refine congrArg (PMF.bind _) (funext fun j => ?_)
    cases b_real <;> cases b_fake
    · rfl
    · by_cases hpos : 0 < j.val
      · simp only [hpos, ↓reduceDIte, cdnoSingleSlotView]
      · have hj0 : j = ⟨0, NeZero.pos n⟩ := Fin.ext (by dsimp only; omega)
        subst hj0
        simp only [hpos, ↓reduceDIte, cdnoZeroFallback]
    · rfl
    · rfl
  change μ.bind (fun x => cdnoSlotDistinguisher TS n b_real b_fake D pk x) = _
  simp only [hunf]
  cases b_real <;> cases b_fake
  · simp only [PMF.bind_const]
  · dsimp only
    pmf_hoist (PMF.uniformOfFintype (Fin n))
    pmf_swap with j
    split_ifs with hpos
    · dsimp only [cdnoInjectAtBlock]
      pmf_swap
    · simp only [PMF.bind_const]
  · dsimp only [cdnoInjectAtBlock]
    pmf_swap
  · simp only [PMF.bind_const]

/-- **CDNO single-slot reduction identity (uniform branch)**: feeding a uniform element of `U` to
`cdnoSlotDistinguisher` reproduces `cdnoHybridGame` identically. -/
theorem translucentChallengeGame_false_cdnoSlotDistinguisher (TS : TranslucentSet PK SK U W)
    (n : ℕ) [NeZero n] (b_real b_fake : Bool)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    translucentChallengeGame TS false (cdnoSlotDistinguisher TS n b_real b_fake D) =
      cdnoHybridGame TS n b_real b_fake D := by
  rw [translucentChallengeGame]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_cdnoSlotDistinguisher_eq]
  cases b_real <;> cases b_fake
  · exact (deniabilityRealGame_cdno_eq TS n false D).symm
  · rw [cdnoHybridGame_false_true_eq]
    simp only [cdnoInjectAtBlock_uniform_eq_real]
  · dsimp only [cdnoHybridGame]
    rw [deniabilityRealGame_cdno_eq]
    simp only [cdnoInjectAtBlock_uniform_eq_real]
  · exact (deniabilityRealGame_cdno_eq TS n true D).symm

/-- **CDNO single-slot reduction identity (translucent-set branch)**: feeding a sample from
`TS.sampleSDist kp.pk` to `cdnoSlotDistinguisher` reproduces `deniabilityFakeGame` identically. -/
theorem translucentChallengeGame_true_cdnoSlotDistinguisher (TS : TranslucentSet PK SK U W)
    (n : ℕ) [NeZero n] (b_real b_fake : Bool)
    (D : DeniabilityView PK Bool (CDNOCoins n U W) (Fin (2 * n) → U) → Game) :
    translucentChallengeGame TS true (cdnoSlotDistinguisher TS n b_real b_fake D) =
      deniabilityFakeGame (cdnoScheme TS n) b_real b_fake D := by
  rw [translucentChallengeGame]
  simp only [↓reduceIte, bind_cdnoSlotDistinguisher_eq]
  cases b_real <;> cases b_fake
  · rw [deniabilityFakeGame_cdno_diag, deniabilityRealGame_cdno_eq]
  · exact (deniabilityFakeGame_cdno_false_true_eq TS n D).symm
  · exact (deniabilityFakeGame_cdno_true_false_eq TS n D).symm
  · rw [deniabilityFakeGame_cdno_diag, deniabilityRealGame_cdno_eq]

/-- Any single-slot injected block passes `consistencyCheck` deterministically. -/
private lemma cdnoInjectAtBlock_consistencyCheck [DecidableEq U] (TS : TranslucentSet PK SK U W)
    (n : ℕ) (pk : PK) (b : Bool) (j : Fin n) (μ : PMF U) :
    cdnoInjectAtBlock TS n pk b j μ (consistencyCheck (cdnoScheme TS n)) = PMF.pure true :=
  Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => by
          simp [cdnoSingleSlotView, consistencyCheck, cdnoScheme]

/-- **CDNO ciphertext-consistency bound (`≤ 1 / n` for every translucent set)**: on EVERY
translucent set (with zero translucency assumption), the public ciphertext-consistency coercer
`consistencyCheck` has advantage at most `(n : ℝ≥0)⁻¹` against `cdnoScheme TS n` (contrasting
with exact advantage `1` for any zero-error public-key scheme). -/
theorem cdnoScheme_consistencyCheck_advantage_le [DecidableEq U] (TS : TranslucentSet PK SK U W)
    (n : ℕ) [NeZero n] (b_real b_fake : Bool) :
    Game.advantage
      (deniabilityRealGame (cdnoScheme TS n) b_fake (consistencyCheck (cdnoScheme TS n)))
      (deniabilityFakeGame (cdnoScheme TS n) b_real b_fake (consistencyCheck (cdnoScheme TS n))) ≤
    (n : ℝ≥0)⁻¹ := by
  have hreal := deniabilityRealGame_consistencyCheck (cdnoScheme TS n) b_fake
  cases b_real <;> cases b_fake
  · simp [deniabilityFakeGame_cdno_diag]
  · rw [deniabilityFakeGame_cdno_false_true_eq, hreal]
    have hconst : (PMF.pure true : Game) =
        TS.keyGen.bind fun _ => (PMF.uniformOfFintype (Fin n)).bind fun _ => PMF.pure true := by
      simp [PMF.bind_const]
    rw [hconst]
    refine Game.advantage_bind_le_nnreal TS.keyGen _ _ fun kp =>
      advantage_bind_fin_of_pos_eq _ _ fun j hpos => ?_
    simp only [hpos, ↓reduceDIte, cdnoInjectAtBlock_consistencyCheck]
  · have heq : deniabilityFakeGame (cdnoScheme TS n) true false
        (consistencyCheck (cdnoScheme TS n)) = PMF.pure true := by
      rw [deniabilityFakeGame_cdno_true_false_eq]
      exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
          cdnoInjectAtBlock_consistencyCheck TS n _ false _ _
    simp [hreal, heq]
  · simp [deniabilityFakeGame_cdno_diag]

end CDNOProofs

/-! ### Construction 2: Exact perfectly sender-deniable one-time-pad / group-mask scheme -/

/-- Coercer transcript in a symmetric (key-deniable) encryption scheme: claimed message, opened
secret pad/key, and ciphertext. -/
@[ext]
structure SymmetricDeniableView (M K CT : Type*) where
  /-- Claimed plaintext `m_fake`. -/
  msg : M
  /-- Opened key/pad `k*`. -/
  key : K
  /-- Observed ciphertext. -/
  ct : CT

/-- A symmetric sender-deniable encryption scheme where the one-time pad/key `K` is both the
decryption key and the secret randomness revealed under coercion. -/
structure SymmetricDeniableScheme (M K CT : Type*) where
  /-- Distribution over one-time secret keys/pads. -/
  keyGen : PMF K
  /-- Deterministic encryption mapping `(m, k)` to a ciphertext. -/
  enc : M → K → CT
  /-- Deterministic decryption mapping `(k, ct)` to a plaintext. -/
  dec : K → CT → M
  /-- Randomized faking algorithm generating a fake key `k*` explaining `ct` as `enc m_fake k*`. -/
  fake : M → K → M → CT → PMF K

section SymmetricOTP

variable {M K CT : Type*}

/-- Decryption correctness of a symmetric sender-deniable encryption scheme. -/
@[expose] def SymmetricDeniableScheme.Correct (S : SymmetricDeniableScheme M K CT) : Prop :=
  ∀ k ∈ S.keyGen.support, ∀ m : M, S.dec k (S.enc m k) = m

/-- Real-world game for a symmetric sender-deniable encryption scheme. -/
@[expose] noncomputable def symmetricDeniabilityRealGame (S : SymmetricDeniableScheme M K CT)
    (m_fake : M) (D : SymmetricDeniableView M K CT → Game) : Game :=
  S.keyGen.bind fun k => D ⟨m_fake, k, S.enc m_fake k⟩

/-- Faked-world game for a symmetric sender-deniable encryption scheme. -/
@[expose] noncomputable def symmetricDeniabilityFakeGame (S : SymmetricDeniableScheme M K CT)
    (m_real m_fake : M) (D : SymmetricDeniableView M K CT → Game) : Game :=
  S.keyGen.bind fun k_real =>
    let ct := S.enc m_real k_real
    (S.fake m_real k_real m_fake ct).bind fun k_fake => D ⟨m_fake, k_fake, ct⟩

/-- Concrete `ε`-bounded symmetric sender-deniability against every coercer `D`. -/
@[expose] def SymmetricSenderDeniableWithError (S : SymmetricDeniableScheme M K CT)
    (ε : ℝ≥0) : Prop :=
  ∀ (m_real m_fake : M) (D : SymmetricDeniableView M K CT → Game),
    Game.advantage (symmetricDeniabilityRealGame S m_fake D)
      (symmetricDeniabilityFakeGame S m_real m_fake D) ≤ ε

/-- Ciphertext-consistency coercer for a symmetric deniable scheme checking
`S.enc v.msg v.key = v.ct`. -/
@[expose] noncomputable def symmetricConsistencyCheck [DecidableEq CT]
    (S : SymmetricDeniableScheme M K CT) : SymmetricDeniableView M K CT → Game :=
  fun v => PMF.pure (decide (S.enc v.msg v.key = v.ct))

/-- Broken symmetric scheme exposing the plaintext directly (`enc m _ = m`, `dec _ ct = ct`),
parameterized by an arbitrary candidate faking algorithm `fakeFn`. -/
@[expose] noncomputable def plaintextExposingSymmetricScheme (M : Type*) [Fintype M] [Nonempty M]
    (fakeFn : M → M → M → M → PMF M) : SymmetricDeniableScheme M M M where
  keyGen := PMF.uniformOfFintype M
  enc m _ := m
  dec _ ct := ct
  fake := fakeFn

/-- `plaintextExposingSymmetricScheme` is trivially correct. -/
theorem plaintextExposingSymmetricScheme_correct (M : Type*) [Fintype M] [Nonempty M]
    (fakeFn : M → M → M → M → PMF M) :
    (plaintextExposingSymmetricScheme M fakeFn).Correct :=
  fun _ _ _ => rfl

/-- **Negative attack witness (symmetric)**: for every `fakeFn` and `m_real ≠ m_fake`,
`plaintextExposingSymmetricScheme` fails symmetric sender-deniability with exact
`Game.advantage = 1` against `symmetricConsistencyCheck`. -/
theorem plaintextExposingSymmetricScheme_advantage_eq_one {M : Type*} [DecidableEq M]
    [Fintype M] [Nonempty M] (fakeFn : M → M → M → M → PMF M)
    {m_real m_fake : M} (hne : m_real ≠ m_fake) :
    let S := plaintextExposingSymmetricScheme M fakeFn
    Game.advantage (symmetricDeniabilityRealGame S m_fake (symmetricConsistencyCheck S))
      (symmetricDeniabilityFakeGame S m_real m_fake (symmetricConsistencyCheck S)) = 1 := by
  have hreal : symmetricDeniabilityRealGame (plaintextExposingSymmetricScheme M fakeFn) m_fake
      (symmetricConsistencyCheck (plaintextExposingSymmetricScheme M fakeFn)) = PMF.pure true := by
    simp [symmetricDeniabilityRealGame, plaintextExposingSymmetricScheme, symmetricConsistencyCheck,
      PMF.bind_const]
  have hfake : symmetricDeniabilityFakeGame (plaintextExposingSymmetricScheme M fakeFn)
      m_real m_fake (symmetricConsistencyCheck (plaintextExposingSymmetricScheme M fakeFn)) =
      PMF.pure false := by
    simp [symmetricDeniabilityFakeGame, plaintextExposingSymmetricScheme, symmetricConsistencyCheck,
      hne.symm, PMF.bind_const]
  dsimp only
  rw [hreal, hfake, Game.advantage_pure_of_ne Bool.false_ne_true.symm]

variable (G : Type*) [AddGroup G] [Fintype G]

/-- **One-time-pad / group-mask sender-deniable scheme** over any finite additive group `G`:
`enc m k = m + k`, `dec k ct = ct - k`, and `fake _ _ m_fake ct = PMF.pure (-m_fake + ct)`. -/
@[expose] noncomputable def otpDeniableScheme : SymmetricDeniableScheme G G G where
  keyGen := PMF.uniformOfFintype G
  enc m k := m + k
  dec k ct := ct - k
  fake _ _ m_fake ct := PMF.pure (-m_fake + ct)

/-- Exact decryption correctness of `otpDeniableScheme`. -/
theorem otpDeniableScheme_correct : (otpDeniableScheme G).Correct := fun _ _ m =>
  add_sub_cancel_right m _

/-- Exact consistency of the faked key in `otpDeniableScheme`. -/
@[simp, scoped grind =]
theorem otpDeniableScheme_fake_consistent {G : Type*} [AddGroup G] [Fintype G]
    (m_real k_real m_fake : G) :
    (otpDeniableScheme G).enc m_fake (-m_fake + (otpDeniableScheme G).enc m_real k_real) =
      (otpDeniableScheme G).enc m_real k_real :=
  add_neg_cancel_left m_fake (m_real + k_real)

/-- Every faked view of `otpDeniableScheme` deterministically passes `symmetricConsistencyCheck`. -/
theorem otpDeniableScheme_fake_passes_consistencyCheck {G : Type*} [AddGroup G] [DecidableEq G]
    [Fintype G] (m_real m_fake : G) :
    symmetricDeniabilityFakeGame (otpDeniableScheme G) m_real m_fake
      (symmetricConsistencyCheck (otpDeniableScheme G)) = PMF.pure true := by
  rw [symmetricDeniabilityFakeGame]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ => ?_
  change ((PMF.pure (-m_fake + (otpDeniableScheme G).enc m_real k)).bind fun k_fake =>
    PMF.pure (decide ((otpDeniableScheme G).enc m_fake k_fake =
      (otpDeniableScheme G).enc m_real k))) = PMF.pure true
  rw [PMF.pure_bind, otpDeniableScheme_fake_consistent]
  simp

/-- **Exact `0`-advantage sender-deniability of the one-time-pad / group-mask scheme**: for every
finite additive group `G`, every pair of messages `m_real, m_fake : G`, and every computationally
unbounded coercer `D`, the real and faked games are identically distributed
(`Game.advantage = 0`). -/
theorem otpDeniableScheme_deniability_advantage_eq_zero {G : Type*} [AddGroup G] [Fintype G]
    (m_real m_fake : G) (D : SymmetricDeniableView G G G → Game) :
    Game.advantage
      (symmetricDeniabilityRealGame (otpDeniableScheme G) m_fake D)
      (symmetricDeniabilityFakeGame (otpDeniableScheme G) m_real m_fake D) = 0 := by
  have heq : symmetricDeniabilityFakeGame (otpDeniableScheme G) m_real m_fake D =
      symmetricDeniabilityRealGame (otpDeniableScheme G) m_fake D := by
    simp only [symmetricDeniabilityFakeGame, symmetricDeniabilityRealGame, otpDeniableScheme,
      PMF.pure_bind]
    have hstep (k : G) :
        D ⟨m_fake, -m_fake + (m_real + k), m_real + k⟩ =
          D ⟨m_fake, (-m_fake + m_real) + k, m_fake + ((-m_fake + m_real) + k)⟩ := by
      congr 2
      · rw [add_assoc]
      · rw [← add_assoc, ← add_assoc, add_neg_cancel, zero_add]
    simp only [hstep]
    simpa only [Equiv.coe_addLeft] using
      Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (-m_fake + m_real))
        (fun k => D ⟨m_fake, k, m_fake + k⟩)
  rw [heq, Game.advantage_self]

/-- `otpDeniableScheme G` satisfies `SymmetricSenderDeniableWithError` with exact error `0`. -/
theorem otpDeniableScheme_senderDeniable :
    SymmetricSenderDeniableWithError (otpDeniableScheme G) 0 :=
  fun m_real m_fake D => le_of_eq (otpDeniableScheme_deniability_advantage_eq_zero m_real m_fake D)

end SymmetricOTP

/-! ### Checked boundary and non-vacuity witnesses -/

section ConcreteWitnesses

open Cslib.Crypto.Protocols.ElGamalMixnet

-- Negative attack witness: concrete `ZMod 5` deterministic binding scheme fails with advantage `1`.
private example
    (fakeFn : Unit → ZMod 5 → ZMod 5 → ZMod 5 →
      BindingCiphertext (ZMod 5) (ZMod 5) → PMF (ZMod 5)) :
    let S := deterministicBindingScheme (ZMod 5) (ZMod 5) fakeFn
    Game.advantage (deniabilityRealGame S (1 : ZMod 5) (consistencyCheck S))
      (deniabilityFakeGame S (0 : ZMod 5) (1 : ZMod 5) (consistencyCheck S)) = 1 :=
  deterministicBinding_advantage_eq_one fakeFn (by decide)

-- Negative attack witness: concrete `ZMod 5` ElGamal fails sender-deniability with advantage `1`.
private example
    (fakeFn : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → Ciphertext (ZMod 5) → PMF (ZMod 5)) :
    let S := elGamalDeniableScheme 5 (1 : ZMod 5) (PMF.uniformOfFintype (ZMod 5)) fakeFn
    Game.advantage
      (deniabilityRealGame S (1 : ZMod 5) (consistencyCheck S))
      (deniabilityFakeGame S (0 : ZMod 5) (1 : ZMod 5) (consistencyCheck S)) = 1 :=
  elGamalDeniableScheme_deniability_advantage_eq_one 5 (1 : ZMod 5)
    (PMF.uniformOfFintype (ZMod 5)) fakeFn (by decide)

-- Negative attack witness (symmetric): `ZMod 5` plaintext-exposing scheme fails with advantage `1`.
private example
    (fakeFn : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → PMF (ZMod 5)) :
    let S := plaintextExposingSymmetricScheme (ZMod 5) fakeFn
    S.Correct ∧
      Game.advantage (symmetricDeniabilityRealGame S (1 : ZMod 5) (symmetricConsistencyCheck S))
        (symmetricDeniabilityFakeGame S (0 : ZMod 5) (1 : ZMod 5)
          (symmetricConsistencyCheck S)) = 1 :=
  ⟨plaintextExposingSymmetricScheme_correct (ZMod 5) fakeFn,
    plaintextExposingSymmetricScheme_advantage_eq_one fakeFn (by decide)⟩

-- Non-vacuity witness (OTP): concrete `ZMod 5` group-mask scheme is correct with advantage `0`.
private example (m_real m_fake : ZMod 5)
    (D : SymmetricDeniableView (ZMod 5) (ZMod 5) (ZMod 5) → Game) :
    (otpDeniableScheme (ZMod 5)).Correct ∧
      Game.advantage
        (symmetricDeniabilityRealGame (otpDeniableScheme (ZMod 5)) m_fake D)
        (symmetricDeniabilityFakeGame (otpDeniableScheme (ZMod 5)) m_real m_fake D) = 0 :=
  ⟨otpDeniableScheme_correct (ZMod 5),
    otpDeniableScheme_deniability_advantage_eq_zero m_real m_fake D⟩

private noncomputable def fin100TranslucentSet : TranslucentSet Unit Unit (Fin 100) Unit where
  keyGen := PMF.pure ⟨(), ()⟩
  sampleS _ _ := 0
  inSet _ u := decide (u = 0)
  inSet_sampleS _ _ _ := by decide

private lemma fin100_prob_eq_zero :
    Game.succProbability ((PMF.uniformOfFintype (Fin 100)).map fun u => decide (u = 0)) =
      (100 : ℝ≥0)⁻¹ := by
  rw [Game.succProbability, Probability.PMF.map_decide_eq_apply_true,
    PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast, Nat.cast_ofNat]

-- Non-vacuity witness (CDNO at `n = 2` on `Fin 100` with singleton `S = {0}`): decryption error
-- `≤ 1 / 25`, count-shift hybrid advantage `≤ 1 / 2`, and consistency-check advantage `≤ 1 / 2`.
private example (b_real b_fake : Bool)
    (D : DeniabilityView Unit Bool (CDNOCoins 2 (Fin 100) Unit) (Fin 4 → Fin 100) → Game) :
    CorrectWithError (cdnoScheme fin100TranslucentSet 2) (1 / 25) ∧
      Game.advantage
        (deniabilityRealGame (cdnoScheme fin100TranslucentSet 2) b_fake D)
        (cdnoHybridGame fin100TranslucentSet 2 b_real b_fake D) ≤ (2 : ℝ≥0)⁻¹ ∧
      Game.advantage
        (deniabilityRealGame (cdnoScheme fin100TranslucentSet 2) b_fake
          (consistencyCheck (cdnoScheme fin100TranslucentSet 2)))
        (deniabilityFakeGame (cdnoScheme fin100TranslucentSet 2) b_real b_fake
          (consistencyCheck (cdnoScheme fin100TranslucentSet 2))) ≤ (2 : ℝ≥0)⁻¹ := by
  have hcorr : CorrectWithError (cdnoScheme fin100TranslucentSet 2) (1 / 25) := by
    have hval : (2 * 2 : ℝ≥0) * (100 : ℝ≥0)⁻¹ = 1 / 25 := by norm_num
    simpa only [Nat.cast_ofNat, hval] using
      cdnoScheme_correctWithError fin100TranslucentSet 2 (δ := (100 : ℝ≥0)⁻¹)
        fun _ _ => le_of_eq fin100_prob_eq_zero
  exact ⟨hcorr,
    by simpa only [Nat.cast_ofNat] using
      cdnoScheme_hybrid_advantage_le fin100TranslucentSet 2 b_real b_fake D,
    by simpa only [Nat.cast_ofNat] using
      cdnoScheme_consistencyCheck_advantage_le fin100TranslucentSet 2 b_real b_fake⟩

-- Negative witness (`decryptionErrorGame`): a scheme that always decrypts to `false` fails
-- decryption on `true` with exact probability `1`.
private example :
    let S : SenderDeniableScheme Unit Unit Bool Unit Unit :=
      ⟨PMF.pure ⟨(), ()⟩, fun _ _ _ => (), fun _ _ => false,
        fun _ _ _ _ _ => PMF.pure ()⟩
    decryptionErrorGame S ⟨(), ()⟩ true = PMF.pure true :=
  Probability.PMF.map_eq_pure_iff.mpr fun _ _ => rfl

-- Direct witness from `CorrectWithError S 0`: a zero-error scheme on `Bool` directly fails
-- sender-deniability with `Game.advantage = 1`, `¬ SenderDeniableWithError S (1 / 2)`, and
-- asymptotic `¬ SenderDeniable` against `consistencyCheck`.
private example
    (fakeFn : Unit → Bool → Bool → Bool → BindingCiphertext Bool Bool → PMF Bool) :
    let S := deterministicBindingScheme Bool Bool fakeFn
    CorrectWithError S 0 ∧
      Game.advantage (deniabilityRealGame S true (consistencyCheck S))
        (deniabilityFakeGame S false true (consistencyCheck S)) = 1 ∧
      ¬ SenderDeniableWithError S (1 / 2) ∧
      ¬ SenderDeniable (fun _ => S) (fun _ => false) (fun _ => true)
          (fun D _ => D) (fun _ => True) := by
  intro S
  have hcorr : CorrectWithError S 0 := fun kp _ m => by
    have hgame : decryptionErrorGame S kp m = PMF.pure false :=
      Probability.PMF.map_eq_pure_iff.mpr fun _ _ => decide_eq_false (not_not.mpr rfl)
    simp only [hgame, Game.succProbability_pure_false, le_rfl]
  refine ⟨hcorr,
    advantage_consistencyCheck_eq_one_of_correctWithError_zero hcorr Bool.false_ne_true,
    not_senderDeniableWithError_of_correctWithError_zero hcorr Bool.false_ne_true (by norm_num),
    not_senderDeniable_of_correctWithError_zero (S := fun _ => S) (fun _ => hcorr)
      (Filter.Eventually.of_forall fun _ => Bool.false_ne_true)
      (fun D _ => D) (fun _ => True) ⟨consistencyCheck S, trivial, fun _ => rfl⟩⟩

-- Boundary witness: under uniform coins, the XOR scheme (`enc _ m r = xor m r`,
-- `dec _ ct = ct`) has `r = true` in the coin support and fails `CorrectWithError S 0`.
private example :
    let S : SenderDeniableScheme Unit Unit Bool Bool Bool :=
      ⟨PMF.pure ⟨(), ()⟩, fun _ m r => xor m r, fun _ ct => ct,
        fun _ m_r _ m_f _ => PMF.pure (xor m_r m_f)⟩
    ¬ CorrectWithError S 0 := by
  intro S hcorr
  have h := (perfectlyCorrect_iff_correctWithError_zero S).mpr hcorr ⟨(), ()⟩
    ((PMF.mem_support_pure_iff _ _).mpr rfl) false true
  exact absurd h (by decide)

-- Negative witness (`translucentChallengeGame`): testing `u = 0` distinguishes
-- `fin100TranslucentSet` samples from uniform elements of `Fin 100` with advantage `99 / 100`.
private example :
    let T : Unit → Fin 100 → Game := fun _ u => PMF.pure (decide (u = 0))
    Game.advantage (translucentChallengeGame fin100TranslucentSet false T)
      (translucentChallengeGame fin100TranslucentSet true T) = 99 / 100 := by
  have htrue : translucentChallengeGame fin100TranslucentSet true
      (fun _ u => PMF.pure (decide (u = 0))) = PMF.pure true := by
    simp [translucentChallengeGame, fin100TranslucentSet, TranslucentSet.sampleSDist,
      Function.comp_def, PMF.bind_const]
  have hfalse : translucentChallengeGame fin100TranslucentSet false
      (fun _ u => PMF.pure (decide (u = 0))) =
      (PMF.uniformOfFintype (Fin 100)).map fun u => decide (u = 0) := by
    simp only [translucentChallengeGame, fin100TranslucentSet, Bool.false_eq_true, ↓reduceIte,
      PMF.pure_bind]
    exact PMF.bind_pure_comp (fun u : Fin 100 => decide (u = 0)) _
  have hpTrue : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  dsimp only
  rw [htrue, hfalse, ← NNReal.coe_inj, Game.coe_advantage, fin100_prob_eq_zero, hpTrue]
  norm_num

-- Negative witness (`cdnoHybridGame`, tightness at `n = 1`): checking whether the first permuted
-- slot equals `0` separates `deniabilityRealGame` from `cdnoHybridGame` with advantage `99 / 100`.
private example :
    let D : DeniabilityView Unit Bool (CDNOCoins 1 (Fin 100) Unit) (Fin 2 → Fin 100) → Game :=
      fun v => PMF.pure (decide (v.ct (v.coins.perm 0) = 0))
    Game.advantage (deniabilityRealGame (cdnoScheme fin100TranslucentSet 1) true D)
      (cdnoHybridGame fin100TranslucentSet 1 false true D) = 99 / 100 := by
  let D : DeniabilityView Unit Bool (CDNOCoins 1 (Fin 100) Unit) (Fin 2 → Fin 100) → Game :=
    fun v => PMF.pure (decide (v.ct (v.coins.perm 0) = 0))
  have hreal : deniabilityRealGame (cdnoScheme fin100TranslucentSet 1) true D = PMF.pure true := by
    rw [deniabilityRealGame, deniabilityRealView, cdnoScheme]
    simp only [fin100TranslucentSet, pmf_norm, D]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    simp [cdnoEnc, cdnoSlotCount_true]
  have hhyb : cdnoHybridGame fin100TranslucentSet 1 false true D =
      (PMF.uniformOfFintype (Fin 100)).map fun u => decide (u = 0) := by
    rw [cdnoHybridGame_false_true_eq]
    simp only [fin100TranslucentSet, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun j => ?_)).trans (PMF.bind_const _ _)
    have hj0 : ¬ 0 < j.val := by omega
    simp only [hj0, ↓reduceDIte, cdnoZeroFallback, D, cdnoEnc, cdnoSlotCount_false,
      Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, PMF.bind_const]
    have hperm (π : Equiv.Perm (Fin (2 * 1))) :
        ((PMF.uniformOfFintype (Fin (2 * 1) → Fin 100)).bind fun u =>
          PMF.pure (decide (u (π 0) = 0))) =
        (PMF.uniformOfFintype (Fin 100)).map fun u => decide (u = 0) := by
      change (PMF.uniformOfFintype (Fin (2 * 1) → Fin 100)).bind
        (PMF.pure ∘ fun u => decide (u (π 0) = 0)) = _
      have heval := Probability.PMF.uniformOfFintype_pi_map_eval
        (ι := Fin (2 * 1)) (π := fun _ => Fin 100) (π 0)
      rw [PMF.bind_pure_comp, ← heval, PMF.map_comp]
      rfl
    simp only [hperm, PMF.bind_const]
  have hpTrue : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  dsimp only
  rw [hreal, hhyb, ← NNReal.coe_inj, Game.coe_advantage, fin100_prob_eq_zero, hpTrue]
  norm_num

end ConcreteWitnesses

end Cslib.Crypto.Protocols.Subversion.Deniable
