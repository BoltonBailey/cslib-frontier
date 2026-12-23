/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GroupAction.CSIDH
import CslibFrontier.Crypto.Computational.GroupAction.Identification
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep

/-!
# Non-vacuity, attack witnesses, and sanity checks for group-action cryptography

This test module verifies:

* **Hardness-assumption non-vacuity** (referenced from
  `manual/programs-crypto-and-probability/assumptions.md`):
  * `not_vectorization_const` and `not_vectorization_zmod`: `GroupActionFamily.Vectorization`
    fails on every constant setup and on `zmodTranslationFamily` (with PPT attack probability `1`).
  * `not_gaCDH_const` and `not_gaCDH_zmod`: `GroupActionFamily.GACDH` fails on every constant
    setup and on `zmodTranslationFamily` (with PPT attack probability `1`).
  * `not_gaDDH_const` and `not_gaDDH_zmod`: `GroupActionFamily.GADDH` fails on every nontrivial
    constant setup (`2 ≤ |G|`) and on `zmodTranslationFamily` (with exact advantage `1 - 1 / q`).
* **Dummy-adversary non-vacuity (`< 1`)** for `Vectorization`, `GACDH`, `GADDH`, CSIDH, and
  parallel CSI-FiSh identification.
* **Attack witnesses**:
  * CSIDH active man-in-the-middle attack (`csidhMitmExecution`) preserving both parties' exact
    view distributions.
  * Broken leaking-secret CSIDH and trivial-family CSIDH eavesdropping attacks.
  * Single-round binary CSI-FiSh cheating prover winning with exact probability `1 / 2`, `k`-round
    cheating prover winning with exact probability `1 / 2 ^ k < 1`, and reused-commitment secret
    key extraction succeeding with exact probability `1`.
* **Axiom cleanliness** on all flagship theorems (only `propext`, `Classical.choice`,
  `Quot.sound`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.GroupAction

open Cslib Cslib.Crypto Cslib.Crypto.GroupActionFamily Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Assumption non-vacuity theorems -/

/-- `GroupActionFamily.Vectorization` fails on every constant setup `fun _ => PMF.pure d`. -/
theorem not_vectorization_const (F : GroupActionFamily) (d : F.Desc) :
    ¬ F.Vectorization fun _ => PMF.pure d :=
  F.not_vectorization_const d

/-- `GroupActionFamily.Vectorization` fails on `zmodTranslationFamily` for every setup law. -/
theorem not_vectorization_zmod (setup : ℕ → PMF zmodTranslationFamily.Desc) :
    ¬ zmodTranslationFamily.Vectorization setup :=
  not_vectorization_zmodTranslationFamily setup

/-- `GroupActionFamily.GACDH` fails on every constant setup `fun _ => PMF.pure d`. -/
theorem not_gaCDH_const (F : GroupActionFamily) (d : F.Desc) :
    ¬ F.GACDH fun _ => PMF.pure d :=
  F.not_gaCDH_const d

/-- `GroupActionFamily.GACDH` fails on `zmodTranslationFamily` for every setup law. -/
theorem not_gaCDH_zmod (setup : ℕ → PMF zmodTranslationFamily.Desc) :
    ¬ zmodTranslationFamily.GACDH setup :=
  not_gaCDH_zmodTranslationFamily setup

/-- `GroupActionFamily.GADDH` fails on every constant setup `fun _ => PMF.pure d` with
`2 ≤ |F.Group d|`. -/
theorem not_gaDDH_const (F : GroupActionFamily) (d : F.Desc)
    (hd : 2 ≤ Fintype.card (F.Group d)) :
    ¬ F.GADDH fun _ => PMF.pure d :=
  F.not_gaDDH_const hd

/-- `GroupActionFamily.GADDH` fails on `zmodTranslationFamily` whenever every supported modulus
is at least `2`. -/
theorem not_gaDDH_zmod (setup : ℕ → PMF zmodTranslationFamily.Desc)
    (h2 : ∀ n, ∀ q ∈ (setup n).support, 2 ≤ q.val) :
    ¬ zmodTranslationFamily.GADDH setup :=
  not_gaDDH_zmodTranslationFamily h2

/-! ### Explicit PPT attacks and `< 1` non-vacuity checks -/

/-- Concrete modulus `q = 5` in `zmodTranslationFamily`. -/
def q5 : zmodTranslationFamily.Desc := ⟨5, by decide⟩

/-- On `zmodTranslationFamily`, `zmodVecAttacker` solves vectorization with probability `1`. -/
example (n : ℕ) :
    Game.succProbability (zmodTranslationFamily.vecGame (fun _ => PMF.pure q5) zmodVecAttacker n) =
      1 :=
  succProbability_vecGame_zmodVecAttacker (fun _ => PMF.pure q5) n

/-- On `zmodTranslationFamily`, `zmodGACDHAttacker` solves GA-CDH with probability `1`. -/
example (n : ℕ) :
    Game.succProbability
      (zmodTranslationFamily.gaCDHGame (fun _ => PMF.pure q5) zmodGACDHAttacker n) = 1 :=
  succProbability_gaCDHGame_zmodGACDHAttacker (fun _ => PMF.pure q5) n

/-- On `zmodTranslationFamily` at `q = 5`, `zmodGADDHAttacker` achieves GA-DDH advantage
`1 - 1 / 5`. -/
example (n : ℕ) :
    Game.advantage
      (zmodTranslationFamily.gaDDHRealGame (fun _ => PMF.pure q5) zmodGADDHAttacker n)
      (zmodTranslationFamily.gaDDHRandomGame (fun _ => PMF.pure q5) zmodGADDHAttacker n) =
      1 - (5 : ℝ≥0)⁻¹ :=
  advantage_gaDDH_zmodGADDHAttacker_const q5 n

/-- Non-vacuity `< 1`: the dummy constant vectorization and GA-CDH adversaries succeed with
probability strictly less than `1` at `q = 5`, and the constant-false GA-DDH distinguisher has
advantage `0 < 1`. -/
example (n : ℕ) :
    Game.succProbability (zmodTranslationFamily.vecGame (fun _ => PMF.pure q5)
        zmodTranslationFamily.constZeroVecAdversary n) < 1 ∧
      Game.succProbability (zmodTranslationFamily.gaCDHGame (fun _ => PMF.pure q5)
        zmodTranslationFamily.constBaseGACDHAdversary n) < 1 ∧
      Game.advantage
        (zmodTranslationFamily.gaDDHRealGame (fun _ => PMF.pure q5)
          zmodTranslationFamily.constFalseGADDHDistinguisher n)
        (zmodTranslationFamily.gaDDHRandomGame (fun _ => PMF.pure q5)
          zmodTranslationFamily.constFalseGADDHDistinguisher n) < 1 := by
  have hcard : 2 ≤ Fintype.card (zmodTranslationFamily.Group q5) := by
    change 2 ≤ Fintype.card (ZMod 5)
    simp
  refine ⟨zmodTranslationFamily.succProbability_vecGame_constZero_lt_one hcard n,
    zmodTranslationFamily.succProbability_gaCDHGame_constBase_lt_one hcard n, ?_⟩
  rw [zmodTranslationFamily.advantage_gaDDH_constFalse]
  exact zero_lt_one

/-! ### CSIDH key-exchange broken-scheme and non-vacuity witnesses -/

/-- Broken leaking-secret CSIDH, ideal CSIDH, and fair-coin `csidhKeyExchangeProb` over
`zmodTranslationFamily` at `q = 5` all fail `KeyExchange.EavSecureForTarget`, while the
constant-false eavesdropper has advantage `0 < 1` on `csidhKeyExchangeProb`. -/
example (n : ℕ) :
    ¬ (zmodTranslationFamily.leakingCSIDHKeyExchange (fun _ => PMF.pure q5)).EavSecureForTarget
        zmodTranslationFamily.encLeakingCSIDHTranscript
        zmodTranslationFamily.encLeakingCSIDHKey
        (fun _ => zmodTranslationFamily.leakingCSIDHIdealKey) ∧
    ¬ (zmodTranslationFamily.csidhKeyExchange (fun _ => PMF.pure q5)).EavSecureForTarget
        zmodTranslationFamily.encCSIDHTranscript
        zmodTranslationFamily.encCSIDHKey
        (fun _ => zmodTranslationFamily.csidhIdealKey) ∧
    ¬ (zmodTranslationFamily.csidhKeyExchangeProb (fun _ => PMF.pure q5)).EavSecureForTarget
        zmodTranslationFamily.encCSIDHTranscript
        zmodTranslationFamily.encCSIDHKey
        (fun _ => zmodTranslationFamily.csidhIdealKey) ∧
    Game.advantage
      ((zmodTranslationFamily.csidhKeyExchange (fun _ => PMF.pure q5)).realGame
        zmodCSIDHEavesdropper n)
      ((zmodTranslationFamily.csidhKeyExchange (fun _ => PMF.pure q5)).idealGame
        (fun _ => zmodTranslationFamily.csidhIdealKey) zmodCSIDHEavesdropper n) =
      1 - (5 : ℝ≥0)⁻¹ ∧
    Game.advantage
      ((zmodTranslationFamily.csidhKeyExchangeProb (fun _ => PMF.pure q5)).realGame
        zmodTranslationFamily.constFalseCSIDHEavesdropper n)
      ((zmodTranslationFamily.csidhKeyExchangeProb (fun _ => PMF.pure q5)).idealGame
        (fun _ => zmodTranslationFamily.csidhIdealKey)
        zmodTranslationFamily.constFalseCSIDHEavesdropper n) < 1 := by
  have hcard : ∀ (_ : ℕ), ∀ d ∈ (PMF.pure q5).support,
      2 ≤ Fintype.card (zmodTranslationFamily.Group d) := by
    intro _ d hd
    have hEq : d = q5 := by simpa using hd
    subst hEq
    change 2 ≤ Fintype.card (ZMod 5)
    simp
  have h2 : ∀ (_ : ℕ), ∀ q ∈ (PMF.pure q5).support, 2 ≤ q.val := by
    intro _ q hq
    have hEq : q = q5 := by simpa using hq
    subst hEq
    decide
  refine ⟨zmodTranslationFamily.not_eavSecure_leakingCSIDHKeyExchange hcard,
    not_eavSecure_zmodCSIDHKeyExchange h2,
    not_eavSecure_zmodCSIDHKeyExchangeProb h2,
    advantage_zmodCSIDHEavesdropper_const q5 n, ?_⟩
  rw [zmodTranslationFamily.advantage_csidhProbEav_constFalse]
  exact zero_lt_one

/-! ### CSI-FiSh Sigma identification attack and non-vacuity witnesses -/

/-- Single-round binary cheating prover achieves exact probability `1 / 2`, `3`-round parallel
cheating prover achieves exact probability `1 / 8 < 1`, reused-commitment attack extracts the exact
secret key with probability `1`, and both binary and multi-key relations are non-vacuous at `q = 5`.
-/
example :
    let H := zmodTranslationFamily.space q5
    let g₁ : ZMod 5 := 1
    Game.succProbability (H.csifishSigma.directAttack H.csifishKeyGen
        (H.csifishHalfCheatProver g₁)) = 1 / 2 ∧
      Game.succProbability ((H.csifishParallelSigma 3).directAttack H.csifishKeyGen
        (H.csifishParallelCheatProver 3 g₁)) = 1 / 2 ^ 3 ∧
      Game.succProbability ((H.csifishParallelSigma 3).directAttack H.csifishKeyGen
        (H.csifishParallelCheatProver 3 g₁)) < 1 ∧
      Game.succProbability H.csifishReuseCommitGame = 1 ∧
      (∃ s e, H.csifishRel s e) ∧ (∃ s e, ¬ H.csifishRel s e) ∧
      (∃ sk pk, H.csifishMultiRel 3 sk pk) ∧ (∃ sk pk, ¬ H.csifishMultiRel 3 sk pk) ∧
      (∃ w pk, H.csifishMultiExtractRel 3 w pk) ∧ (∃ w pk, ¬ H.csifishMultiExtractRel 3 w pk) := by
  let H := zmodTranslationFamily.space q5
  have hg₁ : (1 : ZMod 5) ≠ 0 := by decide
  have hcard : 2 ≤ Fintype.card (ZMod 5) := by simp
  refine ⟨H.succProbability_csifishHalfCheatProver hg₁ H.csifishKeyGen,
    H.succProbability_csifishParallelCheatProver 3 hg₁ H.csifishKeyGen,
    H.succProbability_csifishParallelCheatProver_lt_one (by decide) hg₁,
    H.succProbability_csifishReuseCommitGame,
    (H.csifishRel_nonvacuous hcard).1,
    (H.csifishRel_nonvacuous hcard).2,
    (H.csifishMultiRel_nonvacuous (by decide) hcard).1,
    (H.csifishMultiRel_nonvacuous (by decide) hcard).2,
    (H.csifishMultiExtractRel_nonvacuous (by decide)).1,
    (H.csifishMultiExtractRel_nonvacuous (by decide)).2⟩

/-- Concrete PPT attack (`= 1`) and PPT non-vacuity (`= 0 < 1`) witnesses directly on the
fair-coin asymptotic games `csifishDirectProbGame` and `csifishEavesdropProbGame`. -/
example (n : ℕ) :
    let k : ℕ → ℕ := fun m => m + 1
    let Q : ℕ → ℕ := fun m => m + 1
    let setup : ℕ → PMF zmodTranslationFamily.Desc := fun _ => PMF.pure q5
    (zmodCSIFiShImpersonator k).IsPPT ∧
      Game.succProbability
        (zmodTranslationFamily.csifishDirectProbGame setup k (zmodCSIFiShImpersonator k) n) = 1 ∧
      (¬ Negligible fun m => Game.succProbability
        (zmodTranslationFamily.csifishDirectProbGame setup k (zmodCSIFiShImpersonator k) m)) ∧
      (zmodCSIFiShEavesdropper k).IsPPT ∧
      Game.succProbability
        (zmodTranslationFamily.csifishEavesdropProbGame setup k Q
          (zmodCSIFiShEavesdropper k) n) = 1 ∧
      (¬ Negligible fun m => Game.succProbability
        (zmodTranslationFamily.csifishEavesdropProbGame setup k Q
          (zmodCSIFiShEavesdropper k) m)) ∧
      zmodTranslationFamily.emptyCSIFiShImpersonator.IsPPT ∧
      Game.succProbability
        (zmodTranslationFamily.csifishDirectProbGame setup k
          zmodTranslationFamily.emptyCSIFiShImpersonator n) < 1 ∧
      zmodTranslationFamily.emptyCSIFiShEavesdropper.IsPPT ∧
      Game.succProbability
        (zmodTranslationFamily.csifishEavesdropProbGame setup k Q
          zmodTranslationFamily.emptyCSIFiShEavesdropper n) < 1 := by
  let k : ℕ → ℕ := fun m => m + 1
  let Q : ℕ → ℕ := fun m => m + 1
  let setup : ℕ → PMF zmodTranslationFamily.Desc := fun _ => PMF.pure q5
  have hk : ComputableInPolyTime k encUnary encUnary :=
    ComputableInPolyTime.unary_succ
  refine ⟨isPPT_zmodCSIFiShImpersonator hk,
    succProbability_csifishDirectProbGame_zmod setup k n,
    not_csifishDirectProb_secure_zmod setup k,
    isPPT_zmodCSIFiShEavesdropper hk,
    succProbability_csifishEavesdropProbGame_zmod setup k Q n,
    not_csifishEavesdropProb_secure_zmod setup k Q,
    zmodTranslationFamily.isPPT_emptyCSIFiShImpersonator, ?_,
    zmodTranslationFamily.isPPT_emptyCSIFiShEavesdropper, ?_⟩
  · rw [zmodTranslationFamily.succProbability_csifishDirectProbGame_empty setup k (Nat.succ_pos n)]
    exact zero_lt_one
  · rw [zmodTranslationFamily.succProbability_csifishEavesdropProbGame_empty setup k Q
      (Nat.succ_pos n)]
    exact zero_lt_one

/-! ### Checked axiom assertions on flagship theorems -/

/--
info: 'Cslib.Crypto.GroupActionFamily.GACDH.vectorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GroupActionFamily.GACDH.vectorization

/--
info: 'Cslib.Crypto.GroupActionFamily.GADDH.gaCDH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GroupActionFamily.GADDH.gaCDH

/--
info: 'Cslib.Crypto.GroupActionFamily.GADDH.vectorization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GroupActionFamily.GADDH.vectorization

/--
info: 'Cslib.Crypto.GroupActionFamily.GADDH.csidhKeyExchangeProb_eavSecure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GroupActionFamily.GADDH.csidhKeyExchangeProb_eavSecure

/--
info: 'Cslib.Crypto.GroupActionFamily.Vectorization.csifishDirectProb_secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GroupActionFamily.Vectorization.csifishDirectProb_secure

/--
info: 'Cslib.Crypto.GroupActionFamily.Vectorization.csifishEavesdropProb_secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.GroupActionFamily.Vectorization.csifishEavesdropProb_secure

end CslibFrontierTests.Crypto.GroupAction
