/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Committing
public import CslibFrontier.Init
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# RFC 9771 Committing AEAD Hierarchy (`CMT-1`, `CMT-3`, `CMT-4`)

This module extends `CslibFrontier.Crypto.Computational.Encryption.NonceBased.Committing` with the
full committing AEAD hierarchy of Bellare and Hoang (EUROCRYPT 2022) and RFC 9771:

* **`CMT-1`** (key commitment, already defined in `NonceBased.Committing`): commits to the secret
  key `K`.
* **`CMT-3`** (context commitment, `IsCMT3Collision`, `cmt3Experiment`, `CMT3`): commits to the
  context triple `(K, N, A)` (key, nonce, and associated data).
* **`CMT-4`** (full commitment, already defined in `NonceBased.Committing`): commits to the full
  4-tuple `(K, N, A, M)` (key, nonce, associated data, and plaintext).

We formalize both the **decryption-based** (`CMTD`-style) collision predicates and experiments
(continuing `NonceCipher.CMT1` and `NonceCipher.CMT4`) and the **encryption-based** (`CMTEncClaim`,
`CMTEncCollision`, `IsEncCMT1Collision`, `IsEncCMT3Collision`, `IsEncCMT4Collision`,
`encCMT1Experiment`, `encCMT3Experiment`, `encCMT4Experiment`) counterparts, proving:

1. Exact implications `CMT-4 ⇒ CMT-3 ⇒ CMT-1` concretely (`succProbability_cmt1Experiment_le_cmt3`,
   `succProbability_cmt4Experiment_eq_cmt3`) and asymptotically (`CMT4.cmt3`, `CMT3.cmt1`).
2. Exact equivalence `CMT-3 ↔ CMT-4` for every deterministic `NonceCipher` in the decryption-based
   formulation (`isCMT3Collision_iff_isCMT4Collision`, `cmt4_iff_cmt3`), and for every `Correct`
   `NonceCipher` in the encryption-based formulation
   (`isEncCMT4Collision_iff_isEncCMT3Collision_of_correct`).
3. Explicit uniform strict-PPT reduction `encToDecCMTAdversary` (`isPPT_encToDecCMTAdversary`)
   showing that for any `Correct` cipher, decryption-based `CMT-k` dominates encryption-based
   `CMT-k` for `k ∈ {1, 3, 4}`, together with the `Tidy` converse
   (`isCMT3Collision_iff_exists_encCMT3Collision`).
4. Concrete strict separation witnesses showing `CMT-1 ⇏ CMT-3` (`keyOnlyCipher`) and
   `EncCMT-3 ⇏ EncCMT-4` when decryption correctness is omitted (`contextOnlyCipher`).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.IsCMT3Collision`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isCMT3CollisionBool`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt3Experiment`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT3`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt3GameFor`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT3For`: context-committing (`CMT-3`) collision
  predicate, Boolean checker, typed experiment, and unparameterized / setup-parameterized uniform
  strict-PPT word-level security notions.
* `Cslib.Crypto.Protocols.AEAD.Committing.CMTEncClaim`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMTEncCollision`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encCMTEncClaim`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encCMTEncCollision`: encryption-based committing claims,
  collision candidates, and `enc_structure` encodings.
* `Cslib.Crypto.Protocols.AEAD.Committing.IsEncCMT1Collision`,
  `Cslib.Crypto.Protocols.AEAD.Committing.IsEncCMT3Collision`,
  `Cslib.Crypto.Protocols.AEAD.Committing.IsEncCMT4Collision`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isEncCMT1CollisionBool`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isEncCMT3CollisionBool`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isEncCMT4CollisionBool`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encCMT1Experiment`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encCMT3Experiment`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encCMT4Experiment`: encryption-based `CMT-1`/`3`/`4`
  predicates and experiments.
* `Cslib.Crypto.Protocols.AEAD.Committing.encToDecCMTCollision`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encToDecCMTAdversary`: deterministic and PPT reduction
  from encryption-based to decryption-based committing collisions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.isCMT3Collision_iff_isCMT4Collision`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_cmt1Experiment_le_cmt3`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_cmt4Experiment_eq_cmt3`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT4.cmt3`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT3.cmt1`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT3.cmt4`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4_iff_cmt3`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT4For.cmt3For`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT3For.cmt4For`,
  `Cslib.Crypto.Protocols.AEAD.Committing.CMT3For.cmt1For`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cmt4For_iff_cmt3For`: full decryption-based
  `CMT-4 ↔ CMT-3 ⇒ CMT-1` hierarchy (both unparameterized and with public setup).
* `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_encCMT1Experiment_le_encCMT3`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_encCMT3Experiment_le_encCMT4`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isEncCMT4Collision_iff_isEncCMT3Collision_of_correct`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isPPT_encToDecCMTAdversary`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_encCMT1Experiment_le_cmt1`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_encCMT3Experiment_le_cmt3`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_encCMT4Experiment_le_cmt4`: encryption-
  based hierarchy, correctness collapse `CMT-3 ↔ CMT-4`, and certified reduction to decryption-based
  experiments.
* `Cslib.Crypto.Protocols.AEAD.Committing.cmt1_keyOnlyCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.not_cmt3_keyOnlyCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.not_isEncCMT3Collision_contextOnlyCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.exists_isEncCMT4Collision_contextOnlyCipher`:
  strict separations `CMT-1 ⇏ CMT-3` and `EncCMT-3 ⇏ EncCMT-4` without correctness.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Decryption-based `CMT-3` and the `CMT-4 ↔ CMT-3 ⇒ CMT-1` hierarchy -/

section DecryptionHierarchy

variable {K M D C N : Type}

/-- Context-committing (`CMT-3`) decryption collision predicate: both claims satisfy `validKey` and
`validNonce`, the context triples `(k₁, n₁, d₁)` and `(k₂, n₂, d₂)` are distinct, and decrypting
`col.ct` under both claims succeeds (`isSome = true`). -/
@[expose]
def IsCMT3Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) : Prop :=
  validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
    validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
    (col.lhs.key, col.lhs.nonce, col.lhs.ad) ≠ (col.rhs.key, col.rhs.nonce, col.rhs.ad) ∧
    (E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce).isSome = true ∧
    (E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce).isSome = true

/-- Computable Boolean check for `IsCMT3Collision`. -/
@[expose]
def isCMT3CollisionBool [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) : Bool :=
  validKey col.lhs.key && validKey col.rhs.key &&
    validNonce col.lhs.nonce && validNonce col.rhs.nonce &&
    decide ((col.lhs.key, col.lhs.nonce, col.lhs.ad) ≠ (col.rhs.key, col.rhs.nonce, col.rhs.ad)) &&
    (E.decrypt col.lhs.key col.ct col.lhs.ad col.lhs.nonce).isSome &&
    (E.decrypt col.rhs.key col.ct col.rhs.ad col.rhs.nonce).isSome

/-- `isCMT3CollisionBool` reflects `IsCMT3Collision`. -/
@[scoped grind =]
theorem isCMT3CollisionBool_eq_true_iff [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) :
    isCMT3CollisionBool E validKey validNonce col = true ↔
      IsCMT3Collision E validKey validNonce col := by
  simp only [isCMT3CollisionBool, IsCMT3Collision, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

/-- Context-triple inequality `(k₁, n₁, d₁) ≠ (k₂, n₂, d₂)` is equivalent to claim inequality
`lhs ≠ rhs`. -/
theorem context_ne_iff_claim_ne (lhs rhs : CMTClaim K D N) :
    (lhs.key, lhs.nonce, lhs.ad) ≠ (rhs.key, rhs.nonce, rhs.ad) ↔ lhs ≠ rhs := by
  rcases lhs with ⟨k₁, d₁, n₁⟩
  rcases rhs with ⟨k₂, d₂, n₂⟩
  simp only [ne_eq, Prod.mk.injEq, CMTClaim.mk.injEq]
  exact ⟨fun h ⟨hk, hd, hn⟩ => h ⟨hk, hn, hd⟩, fun h ⟨hk, hn, hd⟩ => h ⟨hk, hd, hn⟩⟩

/-- Every `CMT-1` collision is a `CMT-3` collision. -/
theorem isCMT3Collision_of_isCMT1Collision {E : NonceCipher K M D C N}
    {validKey : K → Bool} {validNonce : N → Bool} {col : CMTCollision K D N C}
    (h : E.IsCMT1Collision validKey validNonce col) :
    IsCMT3Collision E validKey validNonce col :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun heq => h.2.2.2.2.1 (congrArg Prod.fst heq), h.2.2.2.2.2⟩

/-- Every `CMT-3` collision is a `CMT-4` collision. -/
theorem IsCMT3Collision.isCMT4Collision {E : NonceCipher K M D C N}
    {validKey : K → Bool} {validNonce : N → Bool} {col : CMTCollision K D N C}
    (h : IsCMT3Collision E validKey validNonce col) :
    E.IsCMT4Collision validKey validNonce col := by
  simpa only [IsCMT3Collision, isCMT4Collision_iff_ne_claim, context_ne_iff_claim_ne] using h

/-- Every `CMT-4` collision is a `CMT-3` collision (by determinism of `E.decrypt`). -/
theorem isCMT3Collision_of_isCMT4Collision {E : NonceCipher K M D C N}
    {validKey : K → Bool} {validNonce : N → Bool} {col : CMTCollision K D N C}
    (h : E.IsCMT4Collision validKey validNonce col) :
    IsCMT3Collision E validKey validNonce col := by
  simpa only [IsCMT3Collision, isCMT4Collision_iff_ne_claim, context_ne_iff_claim_ne] using h

/-- For every deterministic `NonceCipher`, decryption-based `CMT-3` and `CMT-4` collisions
coincide identically. -/
@[simp, scoped grind =]
theorem isCMT3Collision_iff_isCMT4Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) :
    IsCMT3Collision E validKey validNonce col ↔ E.IsCMT4Collision validKey validNonce col :=
  ⟨IsCMT3Collision.isCMT4Collision, isCMT3Collision_of_isCMT4Collision⟩

/-- For a `Correct` cipher, any valid encryption collision with distinct context triples
`(k₁, n₁, d₁) ≠ (k₂, n₂, d₂)` yields a `CMT-3` collision. -/
theorem IsCMT3Collision.of_encrypt_eq {E : NonceCipher K M D C N} (hcorr : E.Correct)
    {validKey : K → Bool} {validNonce : N → Bool}
    {k₁ k₂ : K} {m₁ m₂ : M} {d₁ d₂ : D} {n₁ n₂ : N}
    (hk₁ : validKey k₁ = true) (hk₂ : validKey k₂ = true)
    (hn₁ : validNonce n₁ = true) (hn₂ : validNonce n₂ = true)
    (hne : (k₁, n₁, d₁) ≠ (k₂, n₂, d₂))
    (heq : E.encrypt k₁ m₁ d₁ n₁ = E.encrypt k₂ m₂ d₂ n₂) :
    IsCMT3Collision E validKey validNonce
      ⟨E.encrypt k₁ m₁ d₁ n₁, ⟨k₁, d₁, n₁⟩, ⟨k₂, d₂, n₂⟩⟩ :=
  ⟨hk₁, hk₂, hn₁, hn₂, hne, by rw [hcorr]; rfl, by rw [heq, hcorr]; rfl⟩

/-- Typed `CMT-3` experiment: run `adversary` to produce a candidate collision and output
`isCMT3CollisionBool E validKey validNonce col`. -/
@[expose]
def cmt3Experiment [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTCollision K D N C)) : ProbComp Bool :=
  isCMT3CollisionBool E validKey validNonce <$> adversary

/-- Exact equality of Boolean predicates `isCMT3CollisionBool` and `isCMT4CollisionBool`. -/
@[simp, scoped grind =]
theorem isCMT3CollisionBool_eq_isCMT4CollisionBool [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (col : CMTCollision K D N C) :
    isCMT3CollisionBool E validKey validNonce col =
      E.isCMT4CollisionBool validKey validNonce col := by
  rw [Bool.eq_iff_iff, isCMT3CollisionBool_eq_true_iff, isCMT4CollisionBool_eq_true_iff,
    isCMT3Collision_iff_isCMT4Collision]

/-- Exact experiment equality between `cmt3Experiment` and `cmt4Experiment`. -/
theorem cmt3Experiment_eq_cmt4Experiment [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTCollision K D N C)) :
    cmt3Experiment E validKey validNonce adversary =
      E.cmt4Experiment validKey validNonce adversary :=
  congrArg (· <$> adversary)
    (funext (isCMT3CollisionBool_eq_isCMT4CollisionBool E validKey validNonce))

/-- Concrete monotonicity bound: `CMT-1` winning probability is at most `CMT-3` winning
probability. -/
theorem succProbability_cmt1Experiment_le_cmt3 [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTCollision K D N C)) :
    Game.succProbability (ProbComp.eval (E.cmt1Experiment validKey validNonce adversary)) ≤
      Game.succProbability (ProbComp.eval (cmt3Experiment E validKey validNonce adversary)) :=
  cmt3Experiment_eq_cmt4Experiment E validKey validNonce adversary ▸
    succProbability_cmt1Experiment_le_cmt4 E validKey validNonce adversary

/-- Exact equality of `CMT-3` and `CMT-4` decryption-based winning probabilities. -/
theorem succProbability_cmt4Experiment_eq_cmt3 [DecidableEq K] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTCollision K D N C)) :
    Game.succProbability (ProbComp.eval (E.cmt4Experiment validKey validNonce adversary)) =
      Game.succProbability (ProbComp.eval (cmt3Experiment E validKey validNonce adversary)) :=
  congrArg (Game.succProbability ∘ ProbComp.eval)
    (cmt3Experiment_eq_cmt4Experiment E validKey validNonce adversary).symm

end DecryptionHierarchy

/-! ### 2. Word-level asymptotic `CMT-3` and full `CMT-4 ↔ CMT-3 ⇒ CMT-1` -/

/-- Context-committing security (`CMT-3`) for a family of word-level nonce-based ciphers with
associated data. This uniform strict-PPT family formulation with fixed canonical encoding
`encCMTCollision` and domain predicates `validKey`, `validNonce` is novel to this library (modeled
on `CMT-3` of Bellare and Hoang, EUROCRYPT 2022, and RFC 9771; primary-source section/page
locators have not been verified against the published PDF). It is equivalent to `NonceCipher.CMT4`
(`cmt4_iff_cmt3`) and implies `NonceCipher.CMT1` (`CMT3.cmt1`). -/
@[expose]
def CMT3 (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (cmt3Experiment (E n) (validKey n) (validNonce n) (A n [])))
    (fun _ _ => PMF.pure false)
    (IsPPT encCMTCollision)

/-- `CMT3` yields negligible `cmt3Experiment` winning probability for every PPT adversary. -/
theorem CMT3.negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : CMT3 E validKey validNonce) (A : CMTAdversary) (hA : IsPPT encCMTCollision A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (cmt3Experiment (E n) (validKey n) (validNonce n) (A n [])))) := by
  simpa only [Game.advantage_pure_false] using h A hA

/-- Establish `CMT3` from negligible `cmt3Experiment` winning probability. -/
theorem CMT3.of_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : CMTAdversary, IsPPT encCMTCollision A →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        (cmt3Experiment (E n) (validKey n) (validNonce n) (A n []))))) :
    CMT3 E validKey validNonce := by
  intro A hA
  simpa only [Game.advantage_pure_false] using h A hA

/-- Full context-and-message commitment (`CMT4`) implies context commitment (`CMT3`). -/
theorem CMT4.cmt3
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h4 : CMT4 E validKey validNonce) :
    CMT3 E validKey validNonce := by
  simpa only [CMT3, CMT4, cmt3Experiment_eq_cmt4Experiment] using h4

/-- Context commitment (`CMT3`) implies full commitment (`CMT4`) for deterministic `NonceCipher`. -/
theorem CMT3.cmt4
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h3 : CMT3 E validKey validNonce) :
    CMT4 E validKey validNonce := by
  simpa only [CMT3, CMT4, cmt3Experiment_eq_cmt4Experiment] using h3

/-- Context commitment (`CMT3`) implies key commitment (`CMT1`). -/
theorem CMT3.cmt1
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h3 : CMT3 E validKey validNonce) :
    CMT1 E validKey validNonce :=
  h3.cmt4.cmt1

/-- Exact equivalence between `CMT4` and `CMT3` for deterministic `NonceCipher` families. -/
theorem cmt4_iff_cmt3
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) :
    CMT4 E validKey validNonce ↔ CMT3 E validKey validNonce :=
  ⟨CMT4.cmt3, CMT3.cmt4⟩

/-- Setup-parameterized `CMT-3` game: sample public parameter `d ← setup n`, run `adversary n d`,
and check `IsCMT3Collision` against `E n d`. -/
@[expose]
noncomputable def cmt3GameFor {Param : Type} (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool)
    (adversary : CMTAdversaryFor Param) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    cmt3Experiment (E n d) (validKey n) (validNonce n) (adversary n d)

/-- Exact game equality between `cmt3GameFor` and `cmt4GameFor`. -/
theorem cmt3GameFor_eq_cmt4GameFor {Param : Type} (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool)
    (adversary : CMTAdversaryFor Param) (n : ℕ) :
    cmt3GameFor setup E validKey validNonce adversary n =
      cmt4GameFor setup E validKey validNonce adversary n := by
  simp only [cmt3GameFor, cmt4GameFor, cmt3Experiment_eq_cmt4Experiment]

/-- Setup-parameterized context-committing security (`CMT-3`) for a family of word-level
nonce-based ciphers indexed by a public system parameter `d ← setup n` passed to the adversary.
This uniform strict-PPT formulation with fixed canonical encoding `encCMTCollision` and domain
predicates `validKey`, `validNonce` is novel to this library (modeled on `CMT-3` of Bellare and
Hoang, EUROCRYPT 2022, and RFC 9771, paired with public system parameters as in [BonehShoup2023],
Definition 8.2; primary-source section/page locators for Bellare and Hoang and RFC 9771 have not
been verified against the published PDFs). It is equivalent to `NonceCipher.CMT4For`
(`cmt4For_iff_cmt3For`), implies `NonceCipher.CMT1For` (`CMT3For.cmt1For`), and is achieved by
`CTX` and `DNDK-GCM` under setup-parameterized collision-resistant hashing. -/
@[expose]
def CMT3For {Param : Type} (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (cmt3GameFor setup E validKey validNonce)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => adversary p.1 p.2))

/-- `CMT3For` yields negligible `cmt3GameFor` winning probability for every strict-PPT adversary. -/
theorem CMT3For.negligible {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : CMT3For encParam setup E validKey validNonce) (A : CMTAdversaryFor Param)
    (hA : IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => A p.1 p.2)) :
    Negligible (fun n => Game.succProbability (cmt3GameFor setup E validKey validNonce A n)) :=
  Game.Indistinguishable.negligible_succProbability h A hA

/-- Establish `CMT3For` from negligible `cmt3GameFor` winning probability. -/
theorem CMT3For.of_negligible {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : CMTAdversaryFor Param,
      IsPPTOn (encProd encUnary encParam) encCMTCollision (fun p => A p.1 p.2) →
      Negligible (fun n => Game.succProbability (cmt3GameFor setup E validKey validNonce A n))) :
    CMT3For encParam setup E validKey validNonce :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- Setup-parameterized full context-and-message commitment (`CMT4For`) implies `CMT3For`. -/
theorem CMT4For.cmt3For {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h4 : CMT4For encParam setup E validKey validNonce) :
    CMT3For encParam setup E validKey validNonce := by
  have heq : cmt3GameFor setup E validKey validNonce = cmt4GameFor setup E validKey validNonce :=
    funext fun A => funext fun n => cmt3GameFor_eq_cmt4GameFor setup E validKey validNonce A n
  simpa only [CMT3For, CMT4For, heq] using h4

/-- Setup-parameterized context commitment (`CMT3For`) implies `CMT4For`. -/
theorem CMT3For.cmt4For {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h3 : CMT3For encParam setup E validKey validNonce) :
    CMT4For encParam setup E validKey validNonce := by
  have heq : cmt3GameFor setup E validKey validNonce = cmt4GameFor setup E validKey validNonce :=
    funext fun A => funext fun n => cmt3GameFor_eq_cmt4GameFor setup E validKey validNonce A n
  simpa only [CMT3For, CMT4For, heq] using h3

/-- Setup-parameterized context commitment (`CMT3For`) implies key commitment (`CMT1For`). -/
theorem CMT3For.cmt1For {Param : Type} {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validKey validNonce : ℕ → List Bool → Bool}
    (h3 : CMT3For encParam setup E validKey validNonce) :
    CMT1For encParam setup E validKey validNonce :=
  h3.cmt4For.cmt1For

/-- Exact equivalence between `CMT4For` and `CMT3For` for setup-parameterized deterministic
`NonceCipher` families. -/
theorem cmt4For_iff_cmt3For {Param : Type} (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (E : ℕ → Param → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validKey validNonce : ℕ → List Bool → Bool) :
    CMT4For encParam setup E validKey validNonce ↔
      CMT3For encParam setup E validKey validNonce :=
  ⟨CMT4For.cmt3For, CMT3For.cmt4For⟩

/-! ### 3. Encryption-based `CMT-1` / `CMT-3` / `CMT-4` and `Correct` / `Tidy` bridges -/

section EncryptionHierarchy

variable {K M D C N : Type}

/-- One encryption-input claim `(key, msg, ad, nonce)` for an encryption-based committing AEAD
collision candidate. -/
structure CMTEncClaim (K M D N : Type) where
  /-- Key used for encryption. -/
  key : K
  /-- Plaintext message encrypted. -/
  msg : M
  /-- Associated data authenticated alongside the ciphertext. -/
  ad : D
  /-- Nonce supplied to deterministic encryption. -/
  nonce : N
deriving DecidableEq

/-- An encryption-based committing AEAD collision candidate: two encryption input tuples `lhs` and
`rhs` claimed to produce the same ciphertext under `E.encrypt`. -/
structure CMTEncCollision (K M D N : Type) where
  /-- First encryption input tuple `(k₁, m₁, d₁, n₁)`. -/
  lhs : CMTEncClaim K M D N
  /-- Second encryption input tuple `(k₂, m₂, d₂, n₂)`. -/
  rhs : CMTEncClaim K M D N
deriving DecidableEq

/-- Encryption-based `CMT-1` collision predicate: valid keys/nonces, distinct keys `k₁ ≠ k₂`, and
identical encrypted ciphertexts. -/
@[expose]
def IsEncCMT1Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTEncCollision K M D N) : Prop :=
  validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
    validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
    col.lhs.key ≠ col.rhs.key ∧
    E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce =
      E.encrypt col.rhs.key col.rhs.msg col.rhs.ad col.rhs.nonce

/-- Encryption-based `CMT-3` collision predicate: valid keys/nonces, distinct context triples
`(k₁, n₁, d₁) ≠ (k₂, n₂, d₂)`, and identical encrypted ciphertexts. -/
@[expose]
def IsEncCMT3Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTEncCollision K M D N) : Prop :=
  validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
    validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
    (col.lhs.key, col.lhs.nonce, col.lhs.ad) ≠ (col.rhs.key, col.rhs.nonce, col.rhs.ad) ∧
    E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce =
      E.encrypt col.rhs.key col.rhs.msg col.rhs.ad col.rhs.nonce

/-- Encryption-based `CMT-4` collision predicate: valid keys/nonces, distinct 4-tuples
`(k₁, n₁, d₁, m₁) ≠ (k₂, n₂, d₂, m₂)`, and identical encrypted ciphertexts. -/
@[expose]
def IsEncCMT4Collision (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTEncCollision K M D N) : Prop :=
  validKey col.lhs.key = true ∧ validKey col.rhs.key = true ∧
    validNonce col.lhs.nonce = true ∧ validNonce col.rhs.nonce = true ∧
    (col.lhs.key, col.lhs.nonce, col.lhs.ad, col.lhs.msg) ≠
      (col.rhs.key, col.rhs.nonce, col.rhs.ad, col.rhs.msg) ∧
    E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce =
      E.encrypt col.rhs.key col.rhs.msg col.rhs.ad col.rhs.nonce

/-- Computable Boolean check for `IsEncCMT1Collision`. -/
@[expose]
def isEncCMT1CollisionBool [DecidableEq K] [DecidableEq C]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (col : CMTEncCollision K M D N) : Bool :=
  validKey col.lhs.key && validKey col.rhs.key &&
    validNonce col.lhs.nonce && validNonce col.rhs.nonce &&
    decide (col.lhs.key ≠ col.rhs.key) &&
    decide (E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce =
      E.encrypt col.rhs.key col.rhs.msg col.rhs.ad col.rhs.nonce)

/-- Computable Boolean check for `IsEncCMT3Collision`. -/
@[expose]
def isEncCMT3CollisionBool [DecidableEq K] [DecidableEq D] [DecidableEq N] [DecidableEq C]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (col : CMTEncCollision K M D N) : Bool :=
  validKey col.lhs.key && validKey col.rhs.key &&
    validNonce col.lhs.nonce && validNonce col.rhs.nonce &&
    decide ((col.lhs.key, col.lhs.nonce, col.lhs.ad) ≠
      (col.rhs.key, col.rhs.nonce, col.rhs.ad)) &&
    decide (E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce =
      E.encrypt col.rhs.key col.rhs.msg col.rhs.ad col.rhs.nonce)

/-- Computable Boolean check for `IsEncCMT4Collision`. -/
@[expose]
def isEncCMT4CollisionBool [DecidableEq K] [DecidableEq M] [DecidableEq D] [DecidableEq N]
    [DecidableEq C] (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (col : CMTEncCollision K M D N) : Bool :=
  validKey col.lhs.key && validKey col.rhs.key &&
    validNonce col.lhs.nonce && validNonce col.rhs.nonce &&
    decide ((col.lhs.key, col.lhs.nonce, col.lhs.ad, col.lhs.msg) ≠
      (col.rhs.key, col.rhs.nonce, col.rhs.ad, col.rhs.msg)) &&
    decide (E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce =
      E.encrypt col.rhs.key col.rhs.msg col.rhs.ad col.rhs.nonce)

/-- `isEncCMT1CollisionBool` reflects `IsEncCMT1Collision`. -/
@[simp, scoped grind =]
theorem isEncCMT1CollisionBool_eq_true_iff [DecidableEq K] [DecidableEq C]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (col : CMTEncCollision K M D N) :
    isEncCMT1CollisionBool E validKey validNonce col = true ↔
      IsEncCMT1Collision E validKey validNonce col := by
  simp [isEncCMT1CollisionBool, IsEncCMT1Collision, and_assoc]

/-- `isEncCMT3CollisionBool` reflects `IsEncCMT3Collision`. -/
@[simp, scoped grind =]
theorem isEncCMT3CollisionBool_eq_true_iff [DecidableEq K] [DecidableEq D] [DecidableEq N]
    [DecidableEq C] (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (col : CMTEncCollision K M D N) :
    isEncCMT3CollisionBool E validKey validNonce col = true ↔
      IsEncCMT3Collision E validKey validNonce col := by
  simp only [isEncCMT3CollisionBool, IsEncCMT3Collision, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

/-- `isEncCMT4CollisionBool` reflects `IsEncCMT4Collision`. -/
@[simp, scoped grind =]
theorem isEncCMT4CollisionBool_eq_true_iff [DecidableEq K] [DecidableEq M] [DecidableEq D]
    [DecidableEq N] [DecidableEq C] (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTEncCollision K M D N) :
    isEncCMT4CollisionBool E validKey validNonce col = true ↔
      IsEncCMT4Collision E validKey validNonce col := by
  simp only [isEncCMT4CollisionBool, IsEncCMT4Collision, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

/-- Every encryption-based `CMT-1` collision is an encryption-based `CMT-3` collision. -/
theorem IsEncCMT1Collision.isEncCMT3Collision {E : NonceCipher K M D C N}
    {validKey : K → Bool} {validNonce : N → Bool} {col : CMTEncCollision K M D N}
    (h : IsEncCMT1Collision E validKey validNonce col) :
    IsEncCMT3Collision E validKey validNonce col :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hc => h.2.2.2.2.1 (congrArg Prod.fst hc), h.2.2.2.2.2⟩

/-- Every encryption-based `CMT-3` collision is an encryption-based `CMT-4` collision. -/
theorem IsEncCMT3Collision.isEncCMT4Collision {E : NonceCipher K M D C N}
    {validKey : K → Bool} {validNonce : N → Bool} {col : CMTEncCollision K M D N}
    (h : IsEncCMT3Collision E validKey validNonce col) :
    IsEncCMT4Collision E validKey validNonce col :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hc => by
    simp only [Prod.mk.injEq] at hc
    exact h.2.2.2.2.1 (Prod.ext hc.1 (Prod.ext hc.2.1 hc.2.2.1)), h.2.2.2.2.2⟩

/-- For any `Correct` cipher, encryption-based `CMT-4` and `CMT-3` collisions coincide: fixing
`(k, n, d)` makes `E.encrypt k · d n` injective via `E.decrypt`. -/
theorem isEncCMT4Collision_iff_isEncCMT3Collision_of_correct {E : NonceCipher K M D C N}
    (hcorr : E.Correct) (validKey : K → Bool) (validNonce : N → Bool)
    (col : CMTEncCollision K M D N) :
    IsEncCMT4Collision E validKey validNonce col ↔
      IsEncCMT3Collision E validKey validNonce col := by
  refine ⟨fun ⟨hk₁, hk₂, hn₁, hn₂, hne, heq⟩ => ⟨hk₁, hk₂, hn₁, hn₂, fun hc => ?_, heq⟩,
    IsEncCMT3Collision.isEncCMT4Collision⟩
  simp only [Prod.mk.injEq] at hc
  rcases hc with ⟨hk, hn, hd⟩
  have h1 := hcorr col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce
  have h2 := hcorr col.rhs.key col.rhs.msg col.rhs.ad col.rhs.nonce
  rw [heq, hk, hn, hd] at h1
  exact hne (by simp [hk, hn, hd, Option.some.inj (h1.symm.trans h2)])

/-- Typed encryption-based `CMT-1` experiment. -/
@[expose]
-- negative-witness: exempt (encryption-input form proved equivalent to cmt1Experiment)
def encCMT1Experiment [DecidableEq K] [DecidableEq C]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) : ProbComp Bool :=
  isEncCMT1CollisionBool E validKey validNonce <$> adversary

/-- Typed encryption-based `CMT-3` experiment. -/
@[expose]
-- negative-witness: exempt (encryption-input form proved equivalent to cmt3Experiment)
def encCMT3Experiment [DecidableEq K] [DecidableEq D] [DecidableEq N] [DecidableEq C]
    (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) : ProbComp Bool :=
  isEncCMT3CollisionBool E validKey validNonce <$> adversary

/-- Typed encryption-based `CMT-4` experiment. -/
@[expose]
-- negative-witness: exempt (encryption-input form proved equivalent to cmt4Experiment)
def encCMT4Experiment [DecidableEq K] [DecidableEq M] [DecidableEq D] [DecidableEq N]
    [DecidableEq C] (E : NonceCipher K M D C N) (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) : ProbComp Bool :=
  isEncCMT4CollisionBool E validKey validNonce <$> adversary

private theorem succProbability_map_le {α : Type} {f g : α → Bool}
    (h : ∀ x, f x = true → g x = true) (adv : ProbComp α) :
    Game.succProbability (ProbComp.eval (f <$> adv)) ≤
      Game.succProbability (ProbComp.eval (g <$> adv)) :=
  Game.succProbability_mono (by
    simpa only [ProbComp.eval_map] using Probability.PMF.map_true_mono _ fun x _ => h x)

/-- Concrete monotonicity: encryption-based `CMT-1` success is at most encryption-based `CMT-3`. -/
theorem succProbability_encCMT1Experiment_le_encCMT3 [DecidableEq K] [DecidableEq D]
    [DecidableEq N] [DecidableEq C] (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) :
    Game.succProbability (ProbComp.eval (encCMT1Experiment E validKey validNonce adversary)) ≤
      Game.succProbability (ProbComp.eval (encCMT3Experiment E validKey validNonce adversary)) :=
  succProbability_map_le (fun col h =>
    (isEncCMT3CollisionBool_eq_true_iff E validKey validNonce col).mpr
      ((isEncCMT1CollisionBool_eq_true_iff E validKey validNonce col).mp h).isEncCMT3Collision)
    adversary

/-- Concrete monotonicity: encryption-based `CMT-3` success is at most encryption-based `CMT-4`. -/
theorem succProbability_encCMT3Experiment_le_encCMT4 [DecidableEq K] [DecidableEq M]
    [DecidableEq D] [DecidableEq N] [DecidableEq C] (E : NonceCipher K M D C N)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) :
    Game.succProbability (ProbComp.eval (encCMT3Experiment E validKey validNonce adversary)) ≤
      Game.succProbability (ProbComp.eval (encCMT4Experiment E validKey validNonce adversary)) :=
  succProbability_map_le (fun col h =>
    (isEncCMT4CollisionBool_eq_true_iff E validKey validNonce col).mpr
      ((isEncCMT3CollisionBool_eq_true_iff E validKey validNonce col).mp h).isEncCMT4Collision)
    adversary

/-- For a `Correct` cipher, encryption-based `CMT-4` and `CMT-3` experiments have identical
winning probability. -/
theorem succProbability_encCMT4Experiment_eq_encCMT3_of_correct [DecidableEq K] [DecidableEq M]
    [DecidableEq D] [DecidableEq N] [DecidableEq C] {E : NonceCipher K M D C N} (hcorr : E.Correct)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) :
    Game.succProbability (ProbComp.eval (encCMT4Experiment E validKey validNonce adversary)) =
      Game.succProbability (ProbComp.eval (encCMT3Experiment E validKey validNonce adversary)) := by
  have hfun : isEncCMT4CollisionBool E validKey validNonce =
      isEncCMT3CollisionBool E validKey validNonce :=
    funext fun col => Bool.eq_iff_iff.mpr <| by
      simpa only [isEncCMT4CollisionBool_eq_true_iff, isEncCMT3CollisionBool_eq_true_iff] using
        isEncCMT4Collision_iff_isEncCMT3Collision_of_correct hcorr validKey validNonce col
  simp only [encCMT4Experiment, encCMT3Experiment, hfun]

/-- Deterministic translation from an encryption-based collision candidate to a decryption-based
`CMTCollision`, computing `ct := E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce`. -/
@[expose]
def encToDecCMTCollision (E : NonceCipher K M D C N) (col : CMTEncCollision K M D N) :
    CMTCollision K D N C :=
  ⟨E.encrypt col.lhs.key col.lhs.msg col.lhs.ad col.lhs.nonce,
    ⟨col.lhs.key, col.lhs.ad, col.lhs.nonce⟩,
    ⟨col.rhs.key, col.rhs.ad, col.rhs.nonce⟩⟩

/-- For a `Correct` and `Tidy` cipher, decryption-based `CMT-3` collisions coincide with
encryption-based `CMT-3` collisions producing `col.ct`. -/
theorem isCMT3Collision_iff_exists_encCMT3Collision {E : NonceCipher K M D C N}
    (hcorr : E.Correct) (htidy : E.Tidy)
    (validKey : K → Bool) (validNonce : N → Bool) (col : CMTCollision K D N C) :
    IsCMT3Collision E validKey validNonce col ↔
      ∃ m₁ m₂,
        E.encrypt col.lhs.key m₁ col.lhs.ad col.lhs.nonce = col.ct ∧
        IsEncCMT3Collision E validKey validNonce
          ⟨⟨col.lhs.key, m₁, col.lhs.ad, col.lhs.nonce⟩,
            ⟨col.rhs.key, m₂, col.rhs.ad, col.rhs.nonce⟩⟩ := by
  constructor
  · rintro ⟨hk₁, hk₂, hn₁, hn₂, hne, hd₁, hd₂⟩
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp hd₁
    obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.mp hd₂
    have he₁ := htidy _ _ _ _ _ hm₁
    exact ⟨m₁, m₂, he₁, hk₁, hk₂, hn₁, hn₂, hne, he₁.trans (htidy _ _ _ _ _ hm₂).symm⟩
  · rintro ⟨m₁, m₂, he₁, hk₁, hk₂, hn₁, hn₂, hne, heq⟩
    exact ⟨hk₁, hk₂, hn₁, hn₂, hne, by rw [← he₁, hcorr]; rfl, by rw [← he₁, heq, hcorr]; rfl⟩

private theorem succProbability_encToDec_le {E : NonceCipher K M D C N}
    {P : CMTEncCollision K M D N → Bool} {Q : CMTCollision K D N C → Bool}
    (h : ∀ col, P col = true → Q (encToDecCMTCollision E col) = true)
    (adversary : ProbComp (CMTEncCollision K M D N)) :
    Game.succProbability (ProbComp.eval (P <$> adversary)) ≤
      Game.succProbability (ProbComp.eval (Q <$> (encToDecCMTCollision E <$> adversary))) := by
  rw [Functor.map_map]
  exact succProbability_map_le h adversary

/-- Concrete reduction: for a `Correct` cipher, `encToDecCMTCollision` turns every
encryption-based `CMT-1` collision into a decryption-based `CMT-1` collision. -/
theorem succProbability_encCMT1Experiment_le_cmt1 [DecidableEq K] [DecidableEq C]
    {E : NonceCipher K M D C N} (hcorr : E.Correct)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) :
    Game.succProbability (ProbComp.eval (encCMT1Experiment E validKey validNonce adversary)) ≤
      Game.succProbability (ProbComp.eval
        (E.cmt1Experiment validKey validNonce (encToDecCMTCollision E <$> adversary))) :=
  succProbability_encToDec_le (fun col h => by
    rcases (isEncCMT1CollisionBool_eq_true_iff E validKey validNonce col).mp h with
      ⟨hk₁, hk₂, hn₁, hn₂, hne, heq⟩
    exact (isCMT1CollisionBool_eq_true_iff E validKey validNonce _).mpr
      (IsCMT1Collision.of_encrypt_eq hcorr hk₁ hk₂ hn₁ hn₂ hne heq)) adversary

/-- Concrete reduction: for a `Correct` cipher, `encToDecCMTCollision` turns every
encryption-based `CMT-3` collision into a decryption-based `CMT-3` collision. -/
theorem succProbability_encCMT3Experiment_le_cmt3 [DecidableEq K] [DecidableEq D]
    [DecidableEq N] [DecidableEq C] {E : NonceCipher K M D C N} (hcorr : E.Correct)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) :
    Game.succProbability (ProbComp.eval (encCMT3Experiment E validKey validNonce adversary)) ≤
      Game.succProbability (ProbComp.eval
        (cmt3Experiment E validKey validNonce (encToDecCMTCollision E <$> adversary))) :=
  succProbability_encToDec_le (fun col h => by
    rcases (isEncCMT3CollisionBool_eq_true_iff E validKey validNonce col).mp h with
      ⟨hk₁, hk₂, hn₁, hn₂, hne, heq⟩
    exact (isCMT3CollisionBool_eq_true_iff E validKey validNonce _).mpr
      (IsCMT3Collision.of_encrypt_eq hcorr hk₁ hk₂ hn₁ hn₂ hne heq)) adversary

/-- Concrete reduction: for a `Correct` cipher, `encToDecCMTCollision` turns every
encryption-based `CMT-4` collision into a decryption-based `CMT-4` collision. -/
theorem succProbability_encCMT4Experiment_le_cmt4 [DecidableEq K] [DecidableEq M]
    [DecidableEq D] [DecidableEq N] [DecidableEq C] {E : NonceCipher K M D C N} (hcorr : E.Correct)
    (validKey : K → Bool) (validNonce : N → Bool)
    (adversary : ProbComp (CMTEncCollision K M D N)) :
    Game.succProbability (ProbComp.eval (encCMT4Experiment E validKey validNonce adversary)) ≤
      Game.succProbability (ProbComp.eval
        (E.cmt4Experiment validKey validNonce (encToDecCMTCollision E <$> adversary))) :=
  succProbability_encToDec_le (fun col h => by
    rcases (isEncCMT4CollisionBool_eq_true_iff E validKey validNonce col).mp h with
      ⟨hk₁, hk₂, hn₁, hn₂, hne, heq⟩
    exact (isCMT4CollisionBool_eq_true_iff E validKey validNonce _).mpr
      (IsCMT4Collision.of_encrypt_eq hcorr hk₁ hk₂ hn₁ hn₂ hne heq)) adversary

end EncryptionHierarchy

/-! ### 4. Word-level encoding and certified PPT reduction `encToDecCMTAdversary` -/

/-- Canonical word encoding of `CMTEncClaim (List Bool) (List Bool) (List Bool) (List Bool)`:
framed `key`, framed `msg`, framed `ad`, then raw `nonce`. -/
enc_structure encCMTEncClaim :
    CMTEncClaim (List Bool) (List Bool) (List Bool) (List Bool) where
  key : encBits,
  msg : encBits,
  ad : encBits,
  nonce : encBits

/-- Canonical word encoding of `CMTEncCollision (List Bool) (List Bool) (List Bool) (List Bool)`:
framed `lhs` (`encCMTEncClaim`), then raw `rhs` (`encCMTEncClaim`). -/
enc_structure encCMTEncCollision :
    CMTEncCollision (List Bool) (List Bool) (List Bool) (List Bool) where
  lhs : encCMTEncClaim,
  rhs : encCMTEncClaim

/-- A uniform encryption-based committing-AEAD adversary receiving `(1^n, aux)` and outputting a
`CMTEncCollision`. -/
abbrev CMTEncAdversary : Type :=
  ℕ → List Bool → ProbComp (CMTEncCollision (List Bool) (List Bool) (List Bool) (List Bool))

/-- Uniform reduction lifting an encryption-based committing adversary to a decryption-based
`CMTAdversary` via `encToDecCMTCollision`. -/
@[expose]
def encToDecCMTAdversary
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adversary : CMTEncAdversary) : CMTAdversary :=
  fun n aux => encToDecCMTCollision (E n) <$> adversary n aux

/-- Input record for polynomial-time evaluation of a word-level cipher family `E n`. -/
structure WordEncryptInput where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Encryption claim `(key, msg, ad, nonce)`. -/
  claim : CMTEncClaim (List Bool) (List Bool) (List Bool) (List Bool)

/-- Canonical word encoding of `WordEncryptInput`: framed unary `secParam`, then raw `claim`. -/
enc_structure encWordEncryptInput : WordEncryptInput where
  secParam : encUnary,
  claim : encCMTEncClaim

/-- Explicit strict-PPT efficiency certificate for `encToDecCMTAdversary`: whenever the cipher's
encryption function is polynomial-time computable in `(1^n, key, msg, ad, nonce)`, translating an
encryption-based adversary preserves `IsPPT`. -/
theorem isPPT_encToDecCMTAdversary
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hEnc : ComputableInPolyTime
      (fun x : WordEncryptInput =>
        (E x.secParam).encrypt x.claim.key x.claim.msg x.claim.ad x.claim.nonce)
      encWordEncryptInput encBits)
    {adversary : CMTEncAdversary} (hA : IsPPT encCMTEncCollision adversary) :
    IsPPT encCMTCollision (encToDecCMTAdversary E adversary) := by
  have hct : ComputableInPolyTime
      (fun p : (ℕ × List Bool) ×
          CMTEncCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (E p.1.1).encrypt p.2.lhs.key p.2.lhs.msg p.2.lhs.ad p.2.lhs.nonce)
      (encProd (encProd encUnary encBits) encCMTEncCollision) encBits :=
    hEnc.comp (show ComputableInPolyTime
      (fun p : (ℕ × List Bool) ×
          CMTEncCollision (List Bool) (List Bool) (List Bool) (List Bool) =>
        (⟨p.1.1, p.2.lhs⟩ : WordEncryptInput)) _ encWordEncryptInput by realize_ppt)
  refine hA.map_with ?_
  unfold encToDecCMTCollision
  realize_ppt

/-! ### 5. Strict separation witnesses (`CMT-1 ⇏ CMT-3` and `EncCMT-3 ⇏ EncCMT-4`) -/

/-- A cipher that binds only the key `k` inside the ciphertext (`delimit k ++ m`) while ignoring
both associated data `d` and nonce `n`. It satisfies `CMT1` unconditionally yet fails `CMT3`
(and `CMT4`). -/
@[expose]
def keyOnlyCipher : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k m _ _ := delimit k ++ m
  decrypt k c _ _ :=
    if delimit k ++ dropDelimited c == c && undelimit c == k then
      some (dropDelimited c)
    else
      none

/-- `keyOnlyCipher` is `Correct`. -/
theorem correct_keyOnlyCipher : keyOnlyCipher.Correct := by
  intro k m _ _
  simp [keyOnlyCipher, undelimit_delimit_append, dropDelimited_delimit_append]

/-- Every accepting decryption of `keyOnlyCipher` forces the key to equal `undelimit ct`, so no
two distinct keys can ever decrypt the same ciphertext. -/
theorem not_isCMT1Collision_keyOnlyCipher (validKey validNonce : List Bool → Bool)
    (col : CMTCollision (List Bool) (List Bool) (List Bool) (List Bool)) :
    ¬ keyOnlyCipher.IsCMT1Collision validKey validNonce col := by
  rintro ⟨_, _, _, _, hne, hd₁, hd₂⟩
  simp only [keyOnlyCipher, Option.isSome_iff_ne_none, ne_eq, ite_eq_right_iff, reduceCtorEq,
    imp_false, not_not, Bool.and_eq_true, beq_iff_eq] at hd₁ hd₂
  exact hne (hd₁.2.symm.trans hd₂.2)

/-- `keyOnlyCipher` satisfies `CMT1` unconditionally for every validity predicate. -/
theorem cmt1_keyOnlyCipher (validKey validNonce : ℕ → List Bool → Bool) :
    CMT1 (fun _ => keyOnlyCipher) validKey validNonce := by
  apply CMT1.of_negligible
  intro A _
  have hzero : ∀ n, Game.succProbability (ProbComp.eval
      (keyOnlyCipher.cmt1Experiment (validKey n) (validNonce n) (A n []))) = 0 := fun n => by
    have hfalse : keyOnlyCipher.isCMT1CollisionBool (validKey n) (validNonce n) = fun _ => false :=
      funext fun col => Bool.eq_false_iff.mpr fun h =>
        not_isCMT1Collision_keyOnlyCipher _ _ col ((isCMT1CollisionBool_eq_true_iff ..).mp h)
    simp [cmt1Experiment, hfalse, ProbComp.eval_map, Game.succProbability]
  negligible using fun n => (hzero n).le

private def keyOnlyCMT3Adversary : CMTAdversary :=
  fun _ _ => pure ⟨delimit [], ⟨[], [], []⟩, ⟨[], [true], []⟩⟩

private theorem isPPT_keyOnlyCMT3Adversary : IsPPT encCMTCollision keyOnlyCMT3Adversary := by
  realize_ppt [keyOnlyCMT3Adversary]

/-- Strict separation `CMT-1 ⇏ CMT-3`: `keyOnlyCipher` satisfies `CMT1` (`cmt1_keyOnlyCipher`)
while failing `CMT3` with probability `1` at every security parameter. -/
theorem not_cmt3_keyOnlyCipher :
    ¬ CMT3 (fun _ => keyOnlyCipher) (fun _ _ => true) (fun _ _ => true) := fun h3 =>
  not_negligible_const one_ne_zero <|
    (h3.negligible keyOnlyCMT3Adversary isPPT_keyOnlyCMT3Adversary).congr fun _ => by
      simp [cmt3Experiment, keyOnlyCMT3Adversary, isCMT3CollisionBool, keyOnlyCipher,
        ProbComp.eval_pure, Game.succProbability]

/-- An intentionally *incorrect* cipher that outputs the context `(k, n, d)` while discarding the
message `m`: it commits to `(k, n, d)` (zero encryption-based `CMT-3` collisions) yet admits
trivial encryption-based `CMT-4` collisions across distinct messages `m₁ ≠ m₂`. This witnesses
why `E.Correct` is necessary in `isEncCMT4Collision_iff_isEncCMT3Collision_of_correct`. -/
@[expose]
def contextOnlyCipher : NonceCipher Bool Bool Bool (Bool × Bool × Bool) Bool where
  encrypt k _ d n := (k, n, d)
  decrypt _ _ _ _ := none

/-- `contextOnlyCipher` admits zero encryption-based `CMT-3` collisions. -/
theorem not_isEncCMT3Collision_contextOnlyCipher (validKey validNonce : Bool → Bool)
    (col : CMTEncCollision Bool Bool Bool Bool) :
    ¬ IsEncCMT3Collision contextOnlyCipher validKey validNonce col := by
  rintro ⟨_, _, _, _, hne, heq⟩
  exact hne heq

/-- `contextOnlyCipher` admits a concrete encryption-based `CMT-4` collision with distinct
messages `false ≠ true`, showing `EncCMT-3 ⇏ EncCMT-4` without `Correct`. -/
theorem exists_isEncCMT4Collision_contextOnlyCipher :
    ∃ col : CMTEncCollision Bool Bool Bool Bool,
      IsEncCMT4Collision contextOnlyCipher (fun _ => true) (fun _ => true) col :=
  ⟨⟨⟨false, false, false, false⟩, ⟨false, true, false, false⟩⟩,
    ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩⟩

end Cslib.Crypto.Protocols.AEAD.Committing
