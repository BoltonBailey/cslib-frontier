/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.Negligible

/-!
# Committing authenticated encryption (`CMT-1` and `CMT-4`)

This module defines key-committing (`CMT-1`) and full context-and-message-committing (`CMT-4`)
security for deterministic nonce-based ciphers with associated data (`NonceCipher`), modeled on
the committing AEAD notions of Bellare and Hoang (EUROCRYPT 2022).

In the decryption-based committing experiment, an adversary outputs a ciphertext `ct` together
with two opening claims `lhs = ⟨k₁, d₁, n₁⟩` and `rhs = ⟨k₂, d₂, n₂⟩` (`CMTCollision K D N C`),
where both keys satisfy `validKey` and both nonces satisfy `validNonce`, and both decryptions
`E.decrypt k₁ ct d₁ n₁ = some m₁` and `E.decrypt k₂ ct d₂ n₂ = some m₂` succeed:
* **`CMT-1` (`IsCMT1Collision`, `cmt1Experiment`, `CMT1`):** the keys differ (`k₁ ≠ k₂`).
* **`CMT-4` (`IsCMT4Collision`, `cmt4Experiment`, `CMT4`):** the full 4-tuples differ
  (`(k₁, n₁, d₁, m₁) ≠ (k₂, n₂, d₂, m₂)`). Because `E.decrypt` is deterministic, this is
  equivalent to `lhs ≠ rhs` (`isCMT4Collision_iff_ne_claim`).

Every `Correct` cipher maps any encryption collision `E.encrypt k₁ m₁ d₁ n₁ = E.encrypt k₂ m₂ d₂ n₂`
to a decryption collision (`IsCMT1Collision.of_encrypt_eq`, `IsCMT4Collision.of_encrypt_eq`), and
for `Tidy` ciphers decryption-based and encryption-based `CMT-4` coincide
(`isCMT4Collision_iff_exists_encrypt_eq`). Because `k₁ ≠ k₂` implies
`(k₁, n₁, d₁, m₁) ≠ (k₂, n₂, d₂, m₂)`, `CMT-4` implies `CMT-1` with a tight concrete winning
probability inequality (`succProbability_cmt1Experiment_le_cmt4`) and asymptotic theorem
(`CMT4.cmt1`).

## Main definitions

* `Cslib.Crypto.NonceCipher.CMTClaim`, `Cslib.Crypto.NonceCipher.CMTCollision`: structured opening
  claims and committing collision candidates, with `enc_structure` encodings `encCMTClaim` and
  `encCMTCollision`.
* `Cslib.Crypto.NonceCipher.IsCMT1Collision`, `Cslib.Crypto.NonceCipher.IsCMT4Collision`,
  `Cslib.Crypto.NonceCipher.isCMT1CollisionBool`, `Cslib.Crypto.NonceCipher.isCMT4CollisionBool`:
  propositional and computable Boolean committing-collision predicates.
* `Cslib.Crypto.NonceCipher.cmt1Experiment`, `Cslib.Crypto.NonceCipher.cmt4Experiment`,
  `Cslib.Crypto.NonceCipher.CMTAdversary`, `Cslib.Crypto.NonceCipher.CMT1`,
  `Cslib.Crypto.NonceCipher.CMT4`: committing AEAD experiments and uniform strict PPT security
  predicates.
* `Cslib.Crypto.NonceCipher.CMTAdversaryFor`, `Cslib.Crypto.NonceCipher.cmt1GameFor`,
  `Cslib.Crypto.NonceCipher.cmt4GameFor`, `Cslib.Crypto.NonceCipher.CMT1For`,
  `Cslib.Crypto.NonceCipher.CMT4For`: setup-parameterized committing AEAD games and security
  predicates where the adversary receives the public system parameter `d ← setup n`.

## Main results

* `Cslib.Crypto.NonceCipher.IsCMT1Collision.isCMT4Collision`,
  `Cslib.Crypto.NonceCipher.isCMT4Collision_iff_ne_claim`,
  `Cslib.Crypto.NonceCipher.IsCMT1Collision.of_encrypt_eq`,
  `Cslib.Crypto.NonceCipher.IsCMT4Collision.of_encrypt_eq`,
  `Cslib.Crypto.NonceCipher.isCMT4Collision_iff_exists_encrypt_eq`: structural characterizations
  relating `CMT-1`, `CMT-4`, encryption collisions, correctness, and tidiness.
* `Cslib.Crypto.NonceCipher.succProbability_cmt1Experiment_le_cmt4`,
  `Cslib.Crypto.NonceCipher.CMT4.cmt1`, `Cslib.Crypto.NonceCipher.CMT4For.cmt1For`: `CMT-4`
  implies `CMT-1` concretely and asymptotically (both unparameterized and with public setup).
-/

public section

namespace Cslib.Crypto.NonceCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

section Typed

variable {K M D C N : Type}

/-- One opening claim `(key, ad, nonce)` for a committing AEAD collision candidate. -/
structure CMTClaim (K D N : Type) where
  /-- Key under which the ciphertext is decrypted. -/
  key : K
  /-- Associated data under which the ciphertext is decrypted. -/
  ad : D
  /-- Nonce under which the ciphertext is decrypted. -/
  nonce : N
deriving DecidableEq

/-- A committing AEAD collision candidate: a ciphertext `ct` together with two opening claims
`lhs` and `rhs`. -/
structure CMTCollision (K D N C : Type) where
  /-- Ciphertext claimed to decrypt under both openings. -/
  ct : C
  /-- First opening claim `(k₁, d₁, n₁)`. -/
  lhs : CMTClaim K D N
  /-- Second opening claim `(k₂, d₂, n₂)`. -/
  rhs : CMTClaim K D N
deriving DecidableEq

/-- Key-committing (`CMT-1`) collision predicate: both claims satisfy `validKey` and `validNonce`,
`lhs.key ≠ rhs.key`, and decrypting `ct` under both claims succeeds (`some _`). -/
@[expose]
def IsCMT1Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) : Prop :=
  validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
    validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
    col.lhs.key ≠ col.rhs.key ∧
    (E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce).isSome = true ∧
    (E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce).isSome = true

/-- Context-and-message-committing (`CMT-4`) collision predicate: both claims satisfy `validKey`
and `validNonce`, decrypting `ct` yields `some m₁` and `some m₂`, and the full 4-tuples
`(k₁, n₁, d₁, m₁)` and `(k₂, n₂, d₂, m₂)` are distinct. -/
@[expose]
def IsCMT4Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) : Prop :=
  validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
    validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
    ∃ m₁ m₂,
      E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce = some m₁ ∧
      E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce = some m₂ ∧
      (col.lhs.key, col.lhs.nonce, col.lhs.ad, m₁) ≠ (col.rhs.key, col.rhs.nonce, col.rhs.ad, m₂)

/-- Computable Boolean check for `IsCMT1Collision`. -/
@[expose]
def isCMT1CollisionBool [DecidableEq K] (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) : Bool :=
  validKey col.lhs.key && validKey col.rhs.key &&
    validNonce col.lhs.nonce && validNonce col.rhs.nonce &&
    decide (col.lhs.key ≠ col.rhs.key) &&
    (E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce).isSome &&
    (E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce).isSome

/-- Computable Boolean check for `IsCMT4Collision`. -/
@[expose]
def isCMT4CollisionBool [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) : Bool :=
  validKey col.lhs.key && validKey col.rhs.key &&
    validNonce col.lhs.nonce && validNonce col.rhs.nonce &&
    decide (col.lhs ≠ col.rhs) &&
    (E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce).isSome &&
    (E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce).isSome

/-- Because `E.decrypt` is deterministic, `IsCMT4Collision` holds if and only if both claims are
valid, distinct (`lhs ≠ rhs`), and both decryptions succeed. -/
theorem isCMT4Collision_iff_ne_claim (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) :
    E.IsCMT4Collision validKey validNonce col ↔
      validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
        validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
        col.lhs ≠ col.rhs ∧
        (E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce).isSome = true ∧
        (E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce).isSome = true := by
  constructor
  · rintro ⟨hk₁, hk₂, hn₁, hn₂, m₁, m₂, hd₁, hd₂, hne⟩
    refine ⟨hk₁, hk₂, hn₁, hn₂, ?_, by simp [hd₁], by simp [hd₂]⟩
    intro heq
    rw [heq] at hd₁
    have hm : m₁ = m₂ := Option.some.inj (hd₁.symm.trans hd₂)
    exact hne (by simp [heq, hm])
  · rintro ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp hd₁
    obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.mp hd₂
    refine ⟨hk₁, hk₂, hn₁, hn₂, m₁, m₂, hm₁, hm₂, ?_⟩
    intro heq
    apply hne
    rcases col with ⟨ct, ⟨k₁, d₁, n₁⟩, ⟨k₂, d₂, n₂⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, _⟩
    rfl

/-- `isCMT1CollisionBool` reflects `IsCMT1Collision`. -/
@[simp, scoped grind =]
theorem isCMT1CollisionBool_eq_true_iff [DecidableEq K] (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) :
    E.isCMT1CollisionBool validKey validNonce col = true ↔
      E.IsCMT1Collision validKey validNonce col := by
  simp [isCMT1CollisionBool, IsCMT1Collision, and_assoc]

/-- `isCMT4CollisionBool` reflects `IsCMT4Collision`. -/
@[simp, scoped grind =]
theorem isCMT4CollisionBool_eq_true_iff [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) :
    E.isCMT4CollisionBool validKey validNonce col = true ↔
      E.IsCMT4Collision validKey validNonce col := by
  rw [isCMT4Collision_iff_ne_claim]
  simp [isCMT4CollisionBool, and_assoc]

/-- Every `CMT-1` collision is a `CMT-4` collision. -/
theorem IsCMT1Collision.isCMT4Collision {E : NonceCipher K M D C N}
    {validKey : K → Bool} {validNonce : N → Bool} {col : CMTCollision K D N C}
    (h : E.IsCMT1Collision validKey validNonce col) :
    E.IsCMT4Collision validKey validNonce col := by
  rw [isCMT4Collision_iff_ne_claim]
  rcases h with ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
  exact ⟨hk₁, hk₂, hn₁, hn₂, fun heq => hne (congrArg CMTClaim.key heq), hd₁, hd₂⟩

/-- For a `Correct` cipher, any valid encryption collision with distinct keys yields a `CMT-1`
collision. -/
theorem IsCMT1Collision.of_encrypt_eq {E : NonceCipher K M D C N} (hcorr : E.Correct)
    {validKey : K → Bool} {validNonce : N → Bool}
    {k₁ k₂ : K} {m₁ m₂ : M} {d₁ d₂ : D} {n₁ n₂ : N}
    (hk₁ : validKey k₁ = true) (hk₂ : validKey k₂ = true)
    (hn₁ : validNonce n₁ = true) (hn₂ : validNonce n₂ = true)
    (hne : k₁ ≠ k₂) (heq : E.encrypt k₁ m₁ d₁ n₁ = E.encrypt k₂ m₂ d₂ n₂) :
    E.IsCMT1Collision validKey validNonce
      ⟨E.encrypt k₁ m₁ d₁ n₁, ⟨k₁, d₁, n₁⟩, ⟨k₂, d₂, n₂⟩⟩ :=
  ⟨hk₁, hk₂, hn₁, hn₂, hne, by rw [hcorr]; rfl, by rw [heq, hcorr]; rfl⟩

/-- For a `Correct` cipher, any valid encryption collision with distinct 4-tuples
`(k₁, n₁, d₁, m₁) ≠ (k₂, n₂, d₂, m₂)` yields a `CMT-4` collision. -/
theorem IsCMT4Collision.of_encrypt_eq {E : NonceCipher K M D C N} (hcorr : E.Correct)
    {validKey : K → Bool} {validNonce : N → Bool}
    {k₁ k₂ : K} {m₁ m₂ : M} {d₁ d₂ : D} {n₁ n₂ : N}
    (hk₁ : validKey k₁ = true) (hk₂ : validKey k₂ = true)
    (hn₁ : validNonce n₁ = true) (hn₂ : validNonce n₂ = true)
    (hne : (k₁, n₁, d₁, m₁) ≠ (k₂, n₂, d₂, m₂))
    (heq : E.encrypt k₁ m₁ d₁ n₁ = E.encrypt k₂ m₂ d₂ n₂) :
    E.IsCMT4Collision validKey validNonce
      ⟨E.encrypt k₁ m₁ d₁ n₁, ⟨k₁, d₁, n₁⟩, ⟨k₂, d₂, n₂⟩⟩ :=
  ⟨hk₁, hk₂, hn₁, hn₂, m₁, m₂, hcorr k₁ m₁ d₁ n₁, heq ▸ hcorr k₂ m₂ d₂ n₂, hne⟩

/-- For a `Correct` and `Tidy` cipher, decryption-based `CMT-4` collisions coincide with
encryption-based collisions producing `col.ct`. -/
theorem isCMT4Collision_iff_exists_encrypt_eq {E : NonceCipher K M D C N}
    (hcorr : E.Correct) (htidy : E.Tidy)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) :
    E.IsCMT4Collision validKey validNonce col ↔
      validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
        validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
        ∃ m₁ m₂,
          E.encrypt col.lhs.key m₁ col.lhs.ad col.lhs.nonce = col.ct ∧
          E.encrypt col.rhs.key m₂ col.rhs.ad col.rhs.nonce = col.ct ∧
          (col.lhs.key, col.lhs.nonce, col.lhs.ad, m₁) ≠
            (col.rhs.key, col.rhs.nonce, col.rhs.ad, m₂) := by
  constructor
  · rintro ⟨hk₁, hk₂, hn₁, hn₂, m₁, m₂, hd₁, hd₂, hne⟩
    exact ⟨hk₁, hk₂, hn₁, hn₂, m₁, m₂, htidy _ _ _ _ _ hd₁, htidy _ _ _ _ _ hd₂, hne⟩
  · rintro ⟨hk₁, hk₂, hn₁, hn₂, m₁, m₂, he₁, he₂, hne⟩
    exact ⟨hk₁, hk₂, hn₁, hn₂, m₁, m₂, he₁ ▸ hcorr _ _ _ _, he₂ ▸ hcorr _ _ _ _, hne⟩

/-- Typed `CMT-1` experiment: run `adversary` to produce a candidate collision and output
`E.isCMT1CollisionBool validKey validNonce col`. -/
@[expose]
def cmt1Experiment [DecidableEq K] (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTCollision K D N C)) : ProbComp Bool :=
  E.isCMT1CollisionBool validKey validNonce <$> adversary

/-- Typed `CMT-4` experiment: run `adversary` to produce a candidate collision and output
`E.isCMT4CollisionBool validKey validNonce col`. -/
@[expose]
def cmt4Experiment [DecidableEq K] [DecidableEq D] [DecidableEq N] (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTCollision K D N C)) : ProbComp Bool :=
  E.isCMT4CollisionBool validKey validNonce <$> adversary

/-- Concrete monotonicity bound: every adversary wins `cmt1Experiment` at most as often as
`cmt4Experiment`. -/
theorem succProbability_cmt1Experiment_le_cmt4 [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTCollision K D N C)) :
    Game.succProbability (ProbComp.eval (E.cmt1Experiment validKey validNonce adversary)) ≤
      Game.succProbability (ProbComp.eval (E.cmt4Experiment validKey validNonce adversary)) := by
  simp only [cmt1Experiment, cmt4Experiment, ProbComp.eval_map]
  refine Game.succProbability_mono (Probability.PMF.map_true_mono _ fun col _ hcol => ?_)
  rw [isCMT1CollisionBool_eq_true_iff] at hcol
  exact (isCMT4CollisionBool_eq_true_iff E validKey validNonce col).mpr hcol.isCMT4Collision

end Typed

/-! ### Word-level encodings and asymptotic `CMT-1` / `CMT-4` security -/

/-- Canonical word encoding of `CMTClaim (List Bool) (List Bool) (List Bool)`: framed `key`,
framed `ad`, then raw `nonce`. -/
enc_structure encCMTClaim : CMTClaim (List Bool) (List Bool) (List Bool) where
  key : encBits,
  ad : encBits,
  nonce : encBits

/-- Canonical word encoding of `CMTCollision (List Bool) (List Bool) (List Bool) (List Bool)`:
framed `ct`, framed `lhs` (`encCMTClaim`), then `rhs` (`encCMTClaim`). -/
enc_structure encCMTCollision :
    CMTCollision (List Bool) (List Bool) (List Bool) (List Bool) where
  ct : encBits,
  lhs : encCMTClaim,
  rhs : encCMTClaim

/-- A uniform committing-AEAD adversary receiving `(1^n, aux)` and outputting a `CMTCollision`. -/
abbrev CMTAdversary : Type :=
  ℕ → List Bool → ProbComp (CMTCollision (List Bool) (List Bool) (List Bool) (List Bool))

/-- Key-committing security (`CMT-1`) for a family of word-level nonce-based ciphers with associated
data. This uniform strict-PPT family formulation with fixed canonical encoding `encCMTCollision`
and domain predicates `validKey`, `validNonce` is novel to this library (modeled on `CMT-1` of
Bellare and Hoang, EUROCRYPT 2022; primary-source section/page locators have not been verified
against the published PDF). It is implied by `CMT4` (`CMT4.cmt1`). -/
@[expose]
def CMT1 (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).cmt1Experiment (validKey n) (validNonce n) (A n [])))
    (fun _ _ => PMF.pure false)
    (IsPPT encCMTCollision)

/-- Context-and-message-committing security (`CMT-4`) for a family of word-level nonce-based
ciphers with associated data. This uniform strict-PPT family formulation with fixed canonical
encoding `encCMTCollision` and domain predicates `validKey`, `validNonce` is novel to this library
(modeled on `CMT-4` of Bellare and Hoang, EUROCRYPT 2022; primary-source section/page locators have
not been verified against the published PDF). It implies `CMT1` (`CMT4.cmt1`). -/
@[expose]
def CMT4 (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).cmt4Experiment (validKey n) (validNonce n) (A n [])))
    (fun _ _ => PMF.pure false)
    (IsPPT encCMTCollision)

/-- `CMT1` yields negligible `cmt1Experiment` winning probability for every PPT adversary. -/
theorem CMT1.negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : CMT1 E validKey validNonce) (A : CMTAdversary) (hA : IsPPT encCMTCollision A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).cmt1Experiment (validKey n) (validNonce n) (A n [])))) := by
  simpa only [Game.advantage_pure_false] using h A hA

/-- Establish `CMT1` from negligible `cmt1Experiment` winning probability. -/
theorem CMT1.of_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : CMTAdversary, IsPPT encCMTCollision A →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        ((E n).cmt1Experiment (validKey n) (validNonce n) (A n []))))) :
    CMT1 E validKey validNonce := by
  intro A hA
  simpa only [Game.advantage_pure_false] using h A hA

/-- `CMT4` yields negligible `cmt4Experiment` winning probability for every PPT adversary. -/
theorem CMT4.negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : CMT4 E validKey validNonce) (A : CMTAdversary) (hA : IsPPT encCMTCollision A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).cmt4Experiment (validKey n) (validNonce n) (A n [])))) := by
  simpa only [Game.advantage_pure_false] using h A hA

/-- Establish `CMT4` from negligible `cmt4Experiment` winning probability. -/
theorem CMT4.of_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : CMTAdversary, IsPPT encCMTCollision A →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        ((E n).cmt4Experiment (validKey n) (validNonce n) (A n []))))) :
    CMT4 E validKey validNonce := by
  intro A hA
  simpa only [Game.advantage_pure_false] using h A hA

/-- Full context-and-message commitment (`CMT4`) implies key commitment (`CMT1`). -/
theorem CMT4.cmt1
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h4 : CMT4 E validKey validNonce) :
    CMT1 E validKey validNonce := by
  apply CMT1.of_negligible
  intro A hA
  have hneg := h4.negligible A hA
  negligible using fun n =>
    succProbability_cmt1Experiment_le_cmt4 (E n) (validKey n) (validNonce n) (A n [])

/-! ### Setup-parameterized `CMT-1` / `CMT-4` security -/

/-- A setup-parameterized committing-AEAD adversary receiving `(1^n, d)` for a public system
parameter `d : Param` and outputting a `CMTCollision`. -/
abbrev CMTAdversaryFor (Param : Type) : Type :=
  ℕ → Param → ProbComp (CMTCollision (List Bool) (List Bool) (List Bool) (List Bool))

/-- Setup-parameterized `CMT-1` game: sample public parameter `d ← setup n`, run `adversary n d`,
and check `IsCMT1Collision` against `E n d`. -/
@[expose]
noncomputable def cmt1GameFor {Param : Type} (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool)
    (adversary : CMTAdversaryFor Param) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    (E n d).cmt1Experiment (validKey n) (validNonce n) (adversary n d)

/-- Setup-parameterized `CMT-4` game: sample public parameter `d ← setup n`, run `adversary n d`,
and check `IsCMT4Collision` against `E n d`. -/
@[expose]
noncomputable def cmt4GameFor {Param : Type} (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool)
    (adversary : CMTAdversaryFor Param) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    (E n d).cmt4Experiment (validKey n) (validNonce n) (adversary n d)

/-- Setup-parameterized key-committing security (`CMT-1`) for a family of word-level nonce-based
ciphers indexed by a public system parameter `d ← setup n` passed to the adversary. This uniform
strict-PPT formulation with fixed canonical encoding `encCMTCollision` and domain predicates
`validKey`, `validNonce` is novel to this library (modeled on `CMT-1` of Bellare and Hoang,
EUROCRYPT 2022, paired with public system parameters as in [BonehShoup2023], Definition 8.2;
primary-source section/page locators for Bellare and Hoang have not been verified against the
published PDF). It is implied by `CMT4For` (`CMT4For.cmt1For`) and is plausible for committing
AEADs built from keyed collision-resistant hash families. -/
@[expose]
def CMT1For {Param : Type} (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (cmt1GameFor setup E validKey validNonce)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => adversary p.1 p.2))

/-- Setup-parameterized context-and-message-committing security (`CMT-4`) for a family of
word-level nonce-based ciphers indexed by a public system parameter `d ← setup n` passed to the
adversary. This uniform strict-PPT formulation with fixed canonical encoding `encCMTCollision`
and domain predicates `validKey`, `validNonce` is novel to this library (modeled on `CMT-4` of
Bellare and Hoang, EUROCRYPT 2022, paired with public system parameters as in [BonehShoup2023],
Definition 8.2; primary-source section/page locators for Bellare and Hoang have not been verified
against the published PDF). It implies `CMT1For` (`CMT4For.cmt1For`) and is plausible for
committing AEADs (such as `CTX` and `DNDK-GCM`) built from keyed collision-resistant hash families.
-/
@[expose]
def CMT4For {Param : Type} (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (cmt4GameFor setup E validKey validNonce)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => adversary p.1 p.2))

/-- `CMT1For` yields negligible `cmt1GameFor` winning probability for every strict-PPT adversary. -/
theorem CMT1For.negligible {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : CMT1For encParam setup E validKey validNonce) (A : CMTAdversaryFor Param)
    (hA : IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => A p.1 p.2)) :
    Negligible (fun n => Game.succProbability (cmt1GameFor setup E validKey validNonce A n)) :=
  Game.Indistinguishable.negligible_succProbability h A hA

/-- Establish `CMT1For` from negligible `cmt1GameFor` winning probability. -/
theorem CMT1For.of_negligible {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : CMTAdversaryFor Param,
      IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => A p.1 p.2) →
      Negligible (fun n => Game.succProbability (cmt1GameFor setup E validKey validNonce A n))) :
    CMT1For encParam setup E validKey validNonce :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- `CMT4For` yields negligible `cmt4GameFor` winning probability for every strict-PPT adversary. -/
theorem CMT4For.negligible {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : CMT4For encParam setup E validKey validNonce) (A : CMTAdversaryFor Param)
    (hA : IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => A p.1 p.2)) :
    Negligible (fun n => Game.succProbability (cmt4GameFor setup E validKey validNonce A n)) :=
  Game.Indistinguishable.negligible_succProbability h A hA

/-- Establish `CMT4For` from negligible `cmt4GameFor` winning probability. -/
theorem CMT4For.of_negligible {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : CMTAdversaryFor Param,
      IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => A p.1 p.2) →
      Negligible (fun n => Game.succProbability (cmt4GameFor setup E validKey validNonce A n))) :
    CMT4For encParam setup E validKey validNonce :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- Concrete monotonicity bound: `cmt1GameFor` winning probability is at most `cmt4GameFor`
winning probability under every public setup distribution. -/
theorem succProbability_cmt1GameFor_le_cmt4GameFor {Param : Type} (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool)
    (adversary : CMTAdversaryFor Param) (n : ℕ) :
    Game.succProbability (cmt1GameFor setup E validKey validNonce adversary n) ≤
      Game.succProbability (cmt4GameFor setup E validKey validNonce adversary n) :=
  Game.succProbability_bind_mono_on_support (setup n) fun d _ =>
    succProbability_cmt1Experiment_le_cmt4 (E n d) (validKey n) (validNonce n) (adversary n d)

/-- Setup-parameterized full context-and-message commitment (`CMT4For`) implies key commitment
(`CMT1For`). -/
theorem CMT4For.cmt1For {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h4 : CMT4For encParam setup E validKey validNonce) :
    CMT1For encParam setup E validKey validNonce := by
  apply CMT1For.of_negligible
  intro A hA
  have hneg := h4.negligible A hA
  negligible using fun n =>
    succProbability_cmt1GameFor_le_cmt4GameFor setup E validKey validNonce A n

end Cslib.Crypto.NonceCipher
