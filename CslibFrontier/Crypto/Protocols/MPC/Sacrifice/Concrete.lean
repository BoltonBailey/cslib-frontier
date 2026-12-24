/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Triples
public import CslibFrontier.Crypto.Protocols.MPC.Sacrifice
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active
import CslibFrontier.Foundations.Data.Fin.NeZero
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete Security for Beaver Triple Sacrificing

Resource-indexed `Game.SuccWithin`, `Game.IndistinguishableWithin`, and sharpness separations
for `CslibFrontier/Crypto/Protocols/MPC/Sacrifice.lean`:

* **Single- and `k`-fold sacrifice soundness (`sacrificeCheckAdvGame`, `sacrificeBatchCheckAdvGame`,
  `sacrificeCheck_succWithin`, `sacrificeBatchCheck_succWithin`):** Whenever `a n * b n ≠ c n`,
  any auxiliary triple distribution `A n` passes `sacrificeCheckGame` with probability at most
  `(q n : ℝ≥0)⁻¹` (`((q n : ℝ≥0)⁻¹) ^ k n` in the `k`-fold parallel game) over arbitrary
  `{Within}`. Corrupted zero triples (`sacrificeConstCheatAdv`, `sacrificeBatchConstCheatAdv`)
  attain exact probability `(q n : ℝ≥0)⁻¹` and `((q n : ℝ≥0)⁻¹) ^ k n`; conversely, allowing the
  adversary to inspect `t` before committing `(f, g, h)` (`sacrificeAdaptiveTripleGame`) enables a
  deterministic probability-`1` break.
* **Opening & transcript simulation privacy (`sacrificeOpeningDistGame`,
  `sacrificeTranscriptRealGame`, `sacrificeTranscript_indistinguishableWithin`):**
  `sacrificeOpeningGame` is `0`-error indistinguishable across arbitrary inputs `(a₁, b₁, t₁)` and
  `(a₂, b₂, t₂)`, and `sacrificeTranscriptRealGame` is `0`-error indistinguishable from
  `sacrificeTranscriptSimGame` whenever `c n = a n * b n`. When `c n ≠ a n * b n` and `t n ≠ 0`,
  the zero-check distinguisher `sacrificeTranscriptTauDistinguisher` achieves advantage `1`
  between `sacrificeTranscriptRealGame` and `sacrificeTranscriptSimGame`.
* **SPDZ MAC-authenticated sacrifice check (`authSacrificeGame`, `authSacrifice_succWithin`,
  `succProbability_authSacrificeGame_honest_of_valid`,
  `succProbability_authSacrificeGame_honest_of_invalid`,
  `succProbability_authSacrificeGame_fullCoalition`):** For any proper corrupt coalition
  `I n ≠ Finset.univ`, freshly sampled additive MAC-key shares and randomized authenticated triple
  shares (`SPDZ.sampleAuthShare`), and an adaptive adversary seeing coalition `I`'s key, value, and
  MAC shares together with `t` and honest parties' broadcast opening shares of `ρ`, `σ`, and `τ`,
  checking `τ' = 0` jointly with batch `MACCheck` on `(ρ', σ', τ')` limits acceptance of any
  invalid candidate triple (`a n * b n ≠ c n`, for arbitrary auxiliary `(f n, g n, h n)`) to at
  most `(3 : ℝ≥0) / q n` over arbitrary `{Within}`. Honest execution (`authSacrificeHonestAdv`)
  accepts valid triples with probability `1` and invalid triples with exact probability
  `(q n : ℝ≥0)⁻¹`, whereas dropping the honest-party requirement (`m = 1`, `I = Finset.univ`)
  exposes `α` directly and allows deterministic probability-`1` forgery
  (`authSacrificeKeyExposureAdv`).

## Scope

* Prime fields `ZMod (q n)` (not general extension fields `𝔽_{p^k}`).
* Input triples `(a, b, c)` and `(f, g, h)` are authenticated via ideal randomized `sampleAuthShare`
  rather than an end-to-end offline preprocessing protocol.
* As in `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active`, the batch `MACCheck` transport on
  `(ρ', σ', τ')` is abstracted to the summed `SPDZ.checkResidual` equation under ideal uniform
  weights `e ← $ᵗ (Fin 3 → ZMod (q n))` (without modeling `macCheckProtocol` commitments or
  coin-flipping).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeCheckAdvGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeConstCheatAdv`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeBatchCheckAdvGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeBatchConstCheatAdv`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeAdaptiveTripleGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeAdaptiveCheatAdv`: single, `k`-fold, and adaptive
  sacrificing soundness games and adversaries.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeOpeningDistGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscriptRealGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscriptSimGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscriptTauDistinguisher`: opening and public
  transcript simulation games and distinguisher.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.AuthSacrificeView`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.AuthSacrificeAdversary`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrificeGame`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrificeHonestAdv`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrificeKeyExposureAdv`: SPDZ MAC-authenticated
  triple sacrificing game with coalition views, batch `MACCheck`, and honest/key-exposure
  adversaries.

## Main results

* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.succProbability_sacrificeCheckAdvGame_const`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeBatchCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.succProbability_sacrificeBatchCheckAdvGame_const`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.succProbability_sacrificeAdaptiveTripleGame_cheat`:
  soundness (`(q n)⁻¹`, `((q n)⁻¹) ^ k n`) and exact sharpness/adaptive attacks.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeOpening_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.sacrificeTranscript_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.advantage_sacrificeTranscriptGame_cheat`: `0`-error
  opening/transcript simulation privacy and `1`-advantage separation when `a n * b n ≠ c n`.
* `Cslib.Crypto.Protocols.MPC.Sacrifice.authSacrifice_succWithin`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.succProbability_authSacrificeGame_honest_of_valid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.succProbability_authSacrificeGame_honest_of_invalid`,
  `Cslib.Crypto.Protocols.MPC.Sacrifice.succProbability_authSacrificeGame_fullCoalition`: SPDZ
  authenticated sacrificing `3 / q` soundness, honest completeness (`1`) and invalid-triple
  survival (`(q n)⁻¹`), and full-coalition (`m = 1`, `I = Finset.univ`) key-exposure break (`1`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Sacrifice

open Cslib.Probability Cslib.Crypto Cslib.ProbComp Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

/-! ### 1. Single and batched sacrificing soundness and corrupted-triple sharpness -/

/-- Concrete single-sacrifice soundness game: adversary `A n` selects an auxiliary triple
`(f, g, h)` before uniform challenge `t ← $ᵗ ZMod (q n)` is sampled in `sacrificeCheckGame`. -/
noncomputable def sacrificeCheckAdvGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c : ∀ n, ZMod (q n))
    (A : ∀ n, ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨f, g, h⟩ ← A n
    sacrificeCheckGame (q n) (a n) (b n) (c n) f g h

/-- Exact `(q n : ℝ≥0)⁻¹` concrete soundness for `sacrificeCheckAdvGame` over arbitrary `{Within}`
when `∀ n, a n * b n ≠ c n`. -/
theorem sacrificeCheck_succWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (a b c : ∀ n, ZMod (q n))
    (habc : ∀ n, a n * b n ≠ c n)
    (Within : ℕ → Resource →
      (∀ n, ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) → Prop) :
    Game.SuccWithin (sacrificeCheckAdvGame q a b c) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ A _
  simp only [sacrificeCheckAdvGame, ProbComp.eval_bind]
  refine (Game.succProbability_bind_eq_of_support _ fun ⟨f, g, h⟩ _ => ?_).le
  ennreal_to_nnreal [Game.succProbability] using
    eval_sacrificeCheckGame_true_eq_inv_of_invalid (habc n) f g h

/-- Corrupted-triple adversary picking `(0, 0, 0)` independently of the challenge. -/
@[expose] def sacrificeConstCheatAdv (q : ℕ → ℕ) :
    ∀ n, ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n)) :=
  fun _ => pure (0, 0, 0)

/-- `sacrificeConstCheatAdv` survives `sacrificeCheckAdvGame` with exact probability `(q n : ℝ≥0)⁻¹`
when `a n * b n ≠ c n`. -/
theorem succProbability_sacrificeCheckAdvGame_const (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (a b c : ∀ n, ZMod (q n)) {n : ℕ} (habc : a n * b n ≠ c n) :
    Game.succProbability (sacrificeCheckAdvGame q a b c (sacrificeConstCheatAdv q) n) =
      (q n : ℝ≥0)⁻¹ := by
  ennreal_to_nnreal [Game.succProbability, sacrificeCheckAdvGame, sacrificeConstCheatAdv,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
    eval_sacrificeCheckGame_true_eq_inv_of_invalid habc 0 0 0

/-- Concrete `k`-fold parallel sacrifice soundness game. -/
noncomputable def sacrificeBatchCheckAdvGame (q k : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c : ∀ n, ZMod (q n))
    (A : ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)) ×
      (Fin (k n) → ZMod (q n)))) (n : ℕ) : Game :=
  ProbComp.eval do
    let ⟨f, g, h⟩ ← A n
    sacrificeBatchCheckGame (q n) (k n) (a n) (b n) (c n) f g h

/-- Exact `((q n : ℝ≥0)⁻¹) ^ k n` concrete soundness for `sacrificeBatchCheckAdvGame` over
arbitrary `{Within}` when `∀ n, a n * b n ≠ c n`. -/
theorem sacrificeBatchCheck_succWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (a b c : ∀ n, ZMod (q n))
    (habc : ∀ n, a n * b n ≠ c n)
    (Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)) ×
        (Fin (k n) → ZMod (q n)))) → Prop) :
    Game.SuccWithin (sacrificeBatchCheckAdvGame q k a b c) Within
      (fun n _ => ((q n : ℝ≥0)⁻¹) ^ k n) := by
  intro n _ A _
  simp only [sacrificeBatchCheckAdvGame, ProbComp.eval_bind]
  refine (Game.succProbability_bind_eq_of_support _ fun ⟨f, g, h⟩ _ => ?_).le
  ennreal_to_nnreal [Game.succProbability] using
    eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid (habc n) f g h

/-- Corrupted-triple adversary choosing `(0, 0, 0)` across all `k n` parallel sacrifices. -/
@[expose] def sacrificeBatchConstCheatAdv (q k : ℕ → ℕ) :
    ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)) ×
      (Fin (k n) → ZMod (q n))) :=
  fun _ => pure (0, 0, 0)

/-- When `a n * b n ≠ c n` and `q n` is prime, `sacrificeBatchConstCheatAdv` survives
`sacrificeBatchCheckAdvGame` with exact probability `((q n : ℝ≥0)⁻¹) ^ k n`. -/
theorem succProbability_sacrificeBatchCheckAdvGame_const (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (a b c : ∀ n, ZMod (q n))
    {n : ℕ} (habc : a n * b n ≠ c n) :
    Game.succProbability
        (sacrificeBatchCheckAdvGame q k a b c (sacrificeBatchConstCheatAdv q k) n) =
      ((q n : ℝ≥0)⁻¹) ^ k n := by
  ennreal_to_nnreal [Game.succProbability, sacrificeBatchCheckAdvGame, sacrificeBatchConstCheatAdv,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
    eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid (k := k n) habc 0 0 0

/-- Counterexample baseline where adversary `A` sees challenge `t` BEFORE choosing `(f, g, h)`. -/
noncomputable def sacrificeAdaptiveTripleGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c : ∀ n, ZMod (q n))
    (A : ∀ n, ZMod (q n) → ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let t ← $ᵗ ZMod (q n)
    let ⟨f, g, h⟩ ← A n t
    return decide (tau t (a n) (b n) (c n) f g h = 0)

/-- Adaptive adversary choosing `h = t * (c - a * b)` with `f = g = 0` to force `τ = 0`. -/
@[expose] def sacrificeAdaptiveCheatAdv (q : ℕ → ℕ) (a b c : ∀ n, ZMod (q n)) :
    ∀ n, ZMod (q n) → ProbComp (ZMod (q n) × ZMod (q n) × ZMod (q n)) :=
  fun n t => pure (0, 0, t * (c n - a n * b n))

/-- When the adversary chooses `(f, g, h)` after seeing `t`, `sacrificeAdaptiveCheatAdv` passes
`sacrificeAdaptiveTripleGame` unconditionally with probability `1`. -/
theorem succProbability_sacrificeAdaptiveTripleGame_cheat (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c : ∀ n, ZMod (q n)) (n : ℕ) :
    Game.succProbability
        (sacrificeAdaptiveTripleGame q a b c (sacrificeAdaptiveCheatAdv q a b c) n) = 1 := by
  have hall : ∀ t : ZMod (q n),
      decide (tau t (a n) (b n) (c n) 0 0 (t * (c n - a n * b n)) = 0) = true := by
    intro t
    refine decide_eq_true ?_
    rw [sacrificeTau_eq]
    ring
  simp only [Game.succProbability_eq_one_iff, sacrificeAdaptiveTripleGame,
    sacrificeAdaptiveCheatAdv, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.pure_bind, hall, PMF.bind_const]

/-! ### 2. Opening uniformity and transcript simulation privacy (`Game.IndistinguishableWithin`) -/

/-- Distinguishing game over the opened pair `(ρ, σ)` from `sacrificeOpeningGame`. -/
noncomputable def sacrificeOpeningDistGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b t : ∀ n, ZMod (q n))
    (D : ∀ n, (ZMod (q n) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let rs ← sacrificeOpeningGame (q n) (a n) (b n) (t n)
    D n rs

/-- Exact `0`-error opening indistinguishability across arbitrary `(a₁, b₁, t₁)` and `(a₂, b₂, t₂)`
over arbitrary `{Within}`. -/
theorem sacrificeOpening_indistinguishableWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a₁ b₁ t₁ a₂ b₂ t₂ : ∀ n, ZMod (q n))
    (Within : ℕ → Resource →
      (∀ n, (ZMod (q n) × ZMod (q n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (sacrificeOpeningDistGame q a₁ b₁ t₁)
      (sacrificeOpeningDistGame q a₂ b₂ t₂) Within (fun _ _ => 0) := by
  intro n _ D _
  simp only [sacrificeOpeningDistGame, ProbComp.eval_bind, eval_sacrificeOpeningGame]
  exact (Game.advantage_self _).le

/-- Real public sacrificing transcript distinguishing game. -/
noncomputable def sacrificeTranscriptRealGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c t : ∀ n, ZMod (q n))
    (D : ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let tr ← sacrificeTranscriptGame (q n) (a n) (b n) (c n) (t n)
    D n tr

/-- Simulated public sacrificing transcript distinguishing game. -/
noncomputable def sacrificeTranscriptSimGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (D : ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let tr ← sacrificeTranscriptSim (q n)
    D n tr

/-- Exact `0`-error transcript simulation indistinguishability over arbitrary `{Within}` whenever
`∀ n, c n = a n * b n`. -/
theorem sacrificeTranscript_indistinguishableWithin {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] (a b c t : ∀ n, ZMod (q n))
    (hc : ∀ n, c n = a n * b n)
    (Within : ℕ → Resource →
      (∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (sacrificeTranscriptRealGame q a b c t)
      (sacrificeTranscriptSimGame q) Within (fun _ _ => 0) := by
  intro n _ D _
  simp only [sacrificeTranscriptRealGame, sacrificeTranscriptSimGame, ProbComp.eval_bind,
    eval_sacrificeTranscriptGame_eq_sim (hc n) (t n)]
  exact (Game.advantage_self _).le

/-- Distinguisher checking whether `τ = 0` in the public sacrificing transcript. -/
@[expose] def sacrificeTranscriptTauDistinguisher (q : ℕ → ℕ) :
    ∀ n, ((ZMod (q n) × ZMod (q n)) × ZMod (q n)) → ProbComp Bool :=
  fun _ tr => pure (decide (tr.2 = 0))

/-- When `c n ≠ a n * b n` and `t n ≠ 0`, `sacrificeTranscriptTauDistinguisher` achieves advantage
`1` directly between `sacrificeTranscriptRealGame` and `sacrificeTranscriptSimGame`. -/
theorem advantage_sacrificeTranscriptGame_cheat (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c t : ∀ n, ZMod (q n)) {n : ℕ} (habc : a n * b n ≠ c n) (ht : t n ≠ 0)
    [NoZeroDivisors (ZMod (q n))] :
    Game.advantage
      (sacrificeTranscriptRealGame q a b c t (sacrificeTranscriptTauDistinguisher q) n)
      (sacrificeTranscriptSimGame q (sacrificeTranscriptTauDistinguisher q) n) = 1 := by
  have hne0 : t n * (c n - a n * b n) ≠ 0 :=
    mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm habc))
  have hreal : sacrificeTranscriptRealGame q a b c t (sacrificeTranscriptTauDistinguisher q) n =
      PMF.pure false := by
    have htau : ∀ fg : ZMod (q n) × ZMod (q n),
        decide (tau (t n) (a n) (b n) (c n) fg.1 fg.2 (fg.1 * fg.2) = 0) = false := fun fg =>
      decide_eq_false (by rw [sacrificeTau_eq]; simpa only [sub_self, sub_zero] using hne0)
    simp only [sacrificeTranscriptRealGame, sacrificeTranscriptTauDistinguisher,
      ProbComp.eval_bind, eval_sacrificeTranscriptGame, PMF.bind_map, Function.comp_def,
      ProbComp.eval_pure, htau, PMF.bind_const]
  have hsim : sacrificeTranscriptSimGame q (sacrificeTranscriptTauDistinguisher q) n =
      PMF.pure true := by
    simp only [sacrificeTranscriptSimGame, sacrificeTranscriptTauDistinguisher, ProbComp.eval_bind,
      eval_sacrificeTranscriptSim, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
      decide_true, PMF.bind_const]
  rw [hreal, hsim, Game.advantage_pure_of_ne Bool.false_ne_true]

/-! ### 3. SPDZ MAC-authenticated sacrifice check with coalition views and batch `MACCheck` -/

/-- Corrupt coalition `I`'s pre-`τ`-opening view in SPDZ authenticated triple sacrificing: its own
additive MAC-key shares, its value and MAC shares of both the candidate and auxiliary triples, the
public challenge `t`, and all honest parties' broadcast value shares of `ρ = t * a - f` and
`σ = b - g`. -/
@[ext] structure AuthSacrificeView (q m : ℕ) (I : Finset (Fin m)) where
  /-- Coalition `I`'s additive shares of the global MAC key `α`. -/
  corruptKeyShares : I → ZMod q
  /-- Coalition `I`'s value and MAC shares of the candidate triple `(⟨a⟩, ⟨b⟩, ⟨c⟩)`. -/
  corruptCand : CorruptAuthTriple I q
  /-- Coalition `I`'s value and MAC shares of the auxiliary triple `(⟨f⟩, ⟨g⟩, ⟨h⟩)`. -/
  corruptSac : CorruptAuthTriple I q
  /-- Public sacrificing challenge `t`. -/
  challenge : ZMod q
  /-- Honest parties' broadcast additive value shares of `ρ = t * a - f`. -/
  honestRhoShares : (Iᶜ : Finset (Fin m)) → ZMod q
  /-- Honest parties' broadcast additive value shares of `σ = b - g`. -/
  honestSigmaShares : (Iᶜ : Finset (Fin m)) → ZMod q
  deriving DecidableEq, Inhabited

/-- Adaptive cheating strategy for corrupt coalition `I` in SPDZ authenticated triple sacrificing:
chooses opening shifts `(δρ, δσ)` on `(ρ, σ)` from `AuthSacrificeView`, then chooses opening shift
`δτ` on `τ` after seeing honest parties' broadcast `τ` value shares, and finally chooses an
additive shift `macShift` on the batch `MACCheck` residual sum after seeing the random weights
`e : Fin 3 → ZMod q`. -/
structure AuthSacrificeAdversary (q m : ℕ) (I : Finset (Fin m)) where
  /-- Additive shifts `(δρ, δσ)` added to the opened scalars `(ρ, σ)`. -/
  openShift : AuthSacrificeView q m I → ZMod q × ZMod q
  /-- Additive shift `δτ` added to the opened check value `τ`. -/
  tauShift : AuthSacrificeView q m I → ((Iᶜ : Finset (Fin m)) → ZMod q) → ZMod q
  /-- Additive shift added to the summed `MACCheck` residual for `(ρ', σ', τ')`. -/
  macShift : AuthSacrificeView q m I → ((Iᶜ : Finset (Fin m)) → ZMod q) →
    (Fin 3 → ZMod q) → ZMod q

/-- Construct the `m`-party `SPDZ.PartyCheckInput` auditing the three opened sacrificing values
`(ρ', σ', τ')` against authenticated shares `(sRho, sSigma, sTau)`. -/
private def sacrificePartyCheckInput {q m : ℕ}
    (sRho sSigma sTau : AuthShare q m) (ρ' σ' τ' : ZMod q)
    (keyShares : Fin m → ZMod q) (weights : Fin 3 → ZMod q) :
    Fin m → PartyCheckInput q 3 :=
  fun i =>
    { opened := ![⟨ρ', sRho.delta⟩, ⟨σ', sSigma.delta⟩, ⟨τ', sTau.delta⟩]
      macShares := ![sRho.macShares i, sSigma.macShares i, sTau.macShares i]
      keyShare := keyShares i
      weights := weights }

private theorem sacrificePartyCheckInput_authenticFor {q m : ℕ} {alpha : ZMod q}
    {sRho sSigma sTau : AuthShare q m} (ρ' σ' τ' : ZMod q)
    (keyShares : Fin m → ZMod q) (weights : Fin 3 → ZMod q)
    (hRho : sRho.Valid alpha) (hSigma : sSigma.Valid alpha) (hTau : sTau.Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    PartyCheckInput.AuthenticFor alpha ![sRho, sSigma, sTau]
      ![⟨ρ', sRho.delta⟩, ⟨σ', sSigma.delta⟩, ⟨τ', sTau.delta⟩] weights
      (sacrificePartyCheckInput sRho sSigma sTau ρ' σ' τ' keyShares weights) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun i l => ?_, fun l => ?_, hkey, fun l => ?_⟩
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l
    · exact hRho
    · exact hSigma
    · exact hTau

private theorem sum_checkResidual_sacrifice_iff {q m : ℕ} {alpha : ZMod q}
    {sRho sSigma sTau : AuthShare q m} (δρ δσ δτ deltaMac : ZMod q)
    (keyShares : Fin m → ZMod q) (weights : Fin 3 → ZMod q)
    (hRho : sRho.Valid alpha) (hSigma : sSigma.Valid alpha) (hTau : sTau.Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    (∑ i : Fin m, checkResidual (sacrificePartyCheckInput sRho sSigma sTau
        (sRho.secret + δρ) (sSigma.secret + δσ) (sTau.secret + δτ) keyShares weights i)) +
        deltaMac = 0 ↔
      alpha * linearCombAddHom ![δρ, δσ, δτ] weights = deltaMac := by
  have hauth := sacrificePartyCheckInput_authenticFor (sRho.secret + δρ) (sSigma.secret + δσ)
    (sTau.secret + δτ) keyShares weights hRho hSigma hTau hkey
  rw [sum_checkResidual_add_eq_zero_iff hauth deltaMac]
  have herr : (fun l : Fin 3 =>
      ((![⟨sRho.secret + δρ, sRho.delta⟩, ⟨sSigma.secret + δσ, sSigma.delta⟩,
          ⟨sTau.secret + δτ, sTau.delta⟩] : Fin 3 → OpenedValue q) l).value -
        (![sRho, sSigma, sTau] l).secret) = ![δρ, δσ, δτ] := by
    ext l
    fin_cases l <;> simp
  rw [herr]

/-- Raw value shares and coalition-`I` MAC/key slices sampled independently of `α` and `t`. -/
private structure SacrificeRawShares (q m : ℕ) (I : Finset (Fin m)) where
  keyI : I → ZMod q
  valShares : Fin 6 → Fin m → ZMod q
  macSharesI : Fin 6 → I → ZMod q

private def SacrificeRawShares.toView {q m : ℕ} {I : Finset (Fin m)}
    (raw : SacrificeRawShares q m I) (t : ZMod q) : AuthSacrificeView q m I where
  corruptKeyShares := raw.keyI
  corruptCand := ⟨I.restrict (raw.valShares 0), I.restrict (raw.valShares 1),
    I.restrict (raw.valShares 2), raw.macSharesI 0, raw.macSharesI 1, raw.macSharesI 2⟩
  corruptSac := ⟨I.restrict (raw.valShares 3), I.restrict (raw.valShares 4),
    I.restrict (raw.valShares 5), raw.macSharesI 3, raw.macSharesI 4, raw.macSharesI 5⟩
  challenge := t
  honestRhoShares := fun j => t * raw.valShares 0 j.val - raw.valShares 3 j.val
  honestSigmaShares := fun j => raw.valShares 1 j.val - raw.valShares 4 j.val

private def SacrificeRawShares.honestTauShares {q m : ℕ} {I : Finset (Fin m)}
    (raw : SacrificeRawShares q m I) (t ρ' σ' : ZMod q) : (Iᶜ : Finset (Fin m)) → ZMod q :=
  fun j => localSacrificeTau j.val t ρ' σ' (raw.valShares 2 j.val)
    ⟨raw.valShares 3 j.val, raw.valShares 4 j.val, raw.valShares 5 j.val⟩

private noncomputable def sampleRawPair (q m : ℕ) [NeZero q] (I : Finset (Fin m)) (s : ZMod q) :
    ProbComp ((Fin m → ZMod q) × (I → ZMod q)) := do
  let v ← ProbComp.sampleAdditiveShares m s
  let gI ← $ᵗ (I → ZMod q)
  return (v, gI)

private noncomputable def sampleSacrificeRawShares (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (vals : Fin 6 → ZMod q) : ProbComp (SacrificeRawShares q m I) := do
  let keyI ← $ᵗ (I → ZMod q)
  let pairs ← ProbComp.sampleEach fun k : Fin 6 => sampleRawPair q m I (vals k)
  return ⟨keyI, fun k => (pairs k).1, fun k => (pairs k).2⟩

private theorem bind_eq_const_of_support {α β : Type*} (μ : PMF α) (f : α → PMF β) (ν : PMF β)
    (h : ∀ a ∈ μ.support, f a = ν) : μ.bind f = ν :=
  (Cslib.Probability.PMF.bind_congr_on_support μ f (fun _ => ν) h).trans (PMF.bind_const μ ν)

private theorem map_sampleAuthShare_val_mac {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha s : ZMod q) :
    (ProbComp.eval (sampleAuthShare q m alpha s)).map
        (fun sh => (sh.valShares, I.restrict sh.macShares)) =
      ProbComp.eval (sampleRawPair q m I s) := by
  simp only [sampleAuthShare, sampleRawPair, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  exact bind_restrict_sampleAdditiveShares I hI (alpha * s) (fun gI => PMF.pure (v, gI))

private theorem bind_sacrificeShares_eq_raw {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q) (vals : Fin 6 → ZMod q)
    {β : Type} (F : SacrificeRawShares q m I → PMF β) :
    (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).bind (fun keyShares =>
      (ProbComp.eval (ProbComp.sampleEach fun k => sampleAuthShare q m alpha (vals k))).bind
        fun sh => F ⟨I.restrict keyShares, fun k => (sh k).valShares,
          fun k => I.restrict (sh k).macShares⟩) =
      (ProbComp.eval (sampleSacrificeRawShares q m I vals)).bind F := by
  simp only [sampleSacrificeRawShares, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [bind_restrict_sampleAdditiveShares I hI alpha (fun keyI =>
    (ProbComp.eval (ProbComp.sampleEach fun k => sampleAuthShare q m alpha (vals k))).bind
      fun sh => F ⟨keyI, fun k => (sh k).valShares, fun k => I.restrict (sh k).macShares⟩)]
  refine congrArg (PMF.bind _) (funext fun keyI => ?_)
  have hpi : PMF.pi (fun k => ProbComp.eval (sampleRawPair q m I (vals k))) =
      (PMF.pi fun k => ProbComp.eval (sampleAuthShare q m alpha (vals k))).map
        (fun sh k => ((sh k).valShares, I.restrict (sh k).macShares)) := by
    rw [← PMF.pi_map (fun k => ProbComp.eval (sampleAuthShare q m alpha (vals k)))
      (fun _ s => (s.valShares, I.restrict s.macShares))]
    exact congrArg PMF.pi (funext fun k => (map_sampleAuthShare_val_mac I hI alpha (vals k)).symm)
  simp only [ProbComp.eval_sampleEach, hpi, PMF.bind_map]
  rfl

private def execSacrificePred {q m : ℕ} {I : Finset (Fin m)}
    (adv : AuthSacrificeAdversary q m I)
    (keyShares : Fin m → ZMod q) (sh : Fin 6 → AuthShare q m)
    (t : ZMod q) (weights : Fin 3 → ZMod q) : Bool :=
  let sRho := t • sh 0 - sh 3
  let sSigma := sh 1 - sh 4
  let view : AuthSacrificeView q m I :=
    { corruptKeyShares := I.restrict keyShares
      corruptCand := AuthTriple.restrict I ⟨sh 0, sh 1, sh 2⟩
      corruptSac := AuthTriple.restrict I ⟨sh 3, sh 4, sh 5⟩
      challenge := t
      honestRhoShares := fun j => sRho.valShares j.val
      honestSigmaShares := fun j => sSigma.valShares j.val }
  let δ := adv.openShift view
  let ρ' := sRho.secret + δ.1
  let σ' := sSigma.secret + δ.2
  let sTau := authSacrificeTau t ρ' σ' (sh 2) (sh 3) (sh 4) (sh 5)
  let honestTau : (Iᶜ : Finset (Fin m)) → ZMod q := fun j => sTau.valShares j.val
  let δτ := adv.tauShift view honestTau
  let τ' := sTau.secret + δτ
  let checkIn := sacrificePartyCheckInput sRho sSigma sTau ρ' σ' τ' keyShares weights
  decide (τ' = 0 ∧
    (∑ i : Fin m, checkResidual (checkIn i)) + adv.macShift view honestTau weights = 0)

private noncomputable def authSacrificeCheckExec (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (a b c f g h : ZMod q)
    (adv : AuthSacrificeAdversary q m I) : ProbComp Bool := do
  let alpha ← $ᵗ ZMod q
  let keyShares ← ProbComp.sampleAdditiveShares m alpha
  let sh ← ProbComp.sampleEach fun k : Fin 6 => sampleAuthShare q m alpha (![a, b, c, f, g, h] k)
  let t ← $ᵗ ZMod q
  let weights ← $ᵗ (Fin 3 → ZMod q)
  return execSacrificePred adv keyShares sh t weights

private def shiftedTauSecret {q : ℕ} (t : ZMod q) (vals : Fin 6 → ZMod q)
    (δρ δσ : ZMod q) : ZMod q :=
  let ρ' := (t * vals 0 - vals 3) + δρ
  let σ' := (vals 1 - vals 4) + δσ
  t * vals 2 - vals 5 - σ' * vals 3 - ρ' * vals 4 - ρ' * σ'

private def rawSacrificePred {q m : ℕ} {I : Finset (Fin m)}
    (vals : Fin 6 → ZMod q) (adv : AuthSacrificeAdversary q m I)
    (raw : SacrificeRawShares q m I) (t alpha : ZMod q) (weights : Fin 3 → ZMod q) : Bool :=
  let view := raw.toView t
  let δ := adv.openShift view
  let honestTau := raw.honestTauShares t ((t * vals 0 - vals 3) + δ.1) ((vals 1 - vals 4) + δ.2)
  let δτ := adv.tauShift view honestTau
  decide (shiftedTauSecret t vals δ.1 δ.2 + δτ = 0 ∧
    alpha * linearCombAddHom ![δ.1, δ.2, δτ] weights = adv.macShift view honestTau weights)

private theorem execSacrificePred_eq_raw {q m : ℕ} [NeZero m]
    {I : Finset (Fin m)} {alpha : ZMod q} {vals : Fin 6 → ZMod q}
    (adv : AuthSacrificeAdversary q m I)
    {keyShares : Fin m → ZMod q} {sh : Fin 6 → AuthShare q m}
    (hkey : (∑ i : Fin m, keyShares i) = alpha)
    (hsh : ∀ k, (sh k).Valid alpha ∧ (sh k).secret = vals k)
    (t : ZMod q) (weights : Fin 3 → ZMod q) :
    execSacrificePred adv keyShares sh t weights =
      rawSacrificePred vals adv ⟨I.restrict keyShares, fun k => (sh k).valShares,
        fun k => I.restrict (sh k).macShares⟩ t alpha weights := by
  unfold execSacrificePred rawSacrificePred
  set raw : SacrificeRawShares q m I :=
    ⟨I.restrict keyShares, fun k => (sh k).valShares, fun k => I.restrict (sh k).macShares⟩
  set sRho := t • sh 0 - sh 3
  set sSigma := sh 1 - sh 4
  have hview : (⟨I.restrict keyShares, AuthTriple.restrict I ⟨sh 0, sh 1, sh 2⟩,
      AuthTriple.restrict I ⟨sh 3, sh 4, sh 5⟩, t, fun j => sRho.valShares j.val,
      fun j => sSigma.valShares j.val⟩ : AuthSacrificeView q m I) = raw.toView t := rfl
  have hRhoS : sRho.secret = t * vals 0 - vals 3 := by simp [sRho, (hsh 0).2, (hsh 3).2]
  have hSigmaS : sSigma.secret = vals 1 - vals 4 := by simp [sSigma, (hsh 1).2, (hsh 4).2]
  dsimp only
  rw [hview]
  set δ := adv.openShift (raw.toView t)
  have hTauS : (authSacrificeTau t (sRho.secret + δ.1) (sSigma.secret + δ.2)
      (sh 2) (sh 3) (sh 4) (sh 5)).secret = shiftedTauSecret t vals δ.1 δ.2 := by
    simp only [authSacrificeTau, AuthShare.secret_addConst, AuthShare.secret_sub,
      AuthShare.secret_smul, hRhoS, hSigmaS, (hsh 2).2, (hsh 3).2, (hsh 4).2, (hsh 5).2,
      shiftedTauSecret]
    ring
  have hTauShares : (fun j : (Iᶜ : Finset (Fin m)) =>
      (authSacrificeTau t (sRho.secret + δ.1) (sSigma.secret + δ.2)
        (sh 2) (sh 3) (sh 4) (sh 5)).valShares j.val) =
      raw.honestTauShares t ((t * vals 0 - vals 3) + δ.1) ((vals 1 - vals 4) + δ.2) :=
    funext fun j => by rw [valShares_authSacrificeTau_eq_localSacrificeTau, hRhoS, hSigmaS]; rfl
  refine decide_eq_decide.mpr ?_
  rw [sum_checkResidual_sacrifice_iff δ.1 δ.2 _ _ keyShares weights
    (((hsh 0).1.smul t).sub (hsh 3).1) ((hsh 1).1.sub (hsh 4).1)
    (valid_authSacrificeTau t _ _ (hsh 2).1 (hsh 3).1 (hsh 4).1 (hsh 5).1) hkey,
    hTauS, hTauShares]

private theorem eval_authSacrificeCheckExec_eq_raw {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (a b c f g h : ZMod q)
    (adv : AuthSacrificeAdversary q m I) :
    ProbComp.eval (authSacrificeCheckExec q m I a b c f g h adv) =
      (ProbComp.eval (sampleSacrificeRawShares q m I ![a, b, c, f, g, h])).bind fun raw =>
      (PMF.uniformOfFintype (ZMod q)).bind fun t =>
      (PMF.uniformOfFintype (ZMod q)).bind fun alpha =>
      (PMF.uniformOfFintype (Fin 3 → ZMod q)).bind fun weights =>
        PMF.pure (rawSacrificePred ![a, b, c, f, g, h] adv raw t alpha weights) := by
  simp only [authSacrificeCheckExec, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  set vals : Fin 6 → ZMod q := ![a, b, c, f, g, h]
  trans ((PMF.uniformOfFintype (ZMod q)).bind fun alpha =>
    (ProbComp.eval (sampleSacrificeRawShares q m I vals)).bind fun raw =>
    (PMF.uniformOfFintype (ZMod q)).bind fun t =>
    (PMF.uniformOfFintype (Fin 3 → ZMod q)).bind fun weights =>
      PMF.pure (rawSacrificePred vals adv raw t alpha weights))
  · refine congrArg (PMF.bind _) (funext fun alpha => ?_)
    rw [← bind_sacrificeShares_eq_raw I hI alpha vals]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keyShares hk =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun sh hsh =>
      congrArg (PMF.bind _) (funext fun t => congrArg (PMF.bind _) (funext fun weights => ?_))
    simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at hsh
    exact congrArg PMF.pure (execSacrificePred_eq_raw adv
      ((ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk)
      (fun k => let h := mem_support_sampleAuthShare alpha (vals k) (hsh k); ⟨h.1, h.2.1⟩)
      t weights)
  · rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

private theorem eval_authSacrificeCheckExec_true_le {q m : ℕ} [Fact (Nat.Prime q)]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {a b c : ZMod q} (habc : a * b ≠ c) (f g h : ZMod q)
    (adv : AuthSacrificeAdversary q m I) :
    (ProbComp.eval (authSacrificeCheckExec q m I a b c f g h adv)) true ≤ 3 / (q : ℝ≥0∞) := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  rw [eval_authSacrificeCheckExec_eq_raw I hI a b c f g h adv]
  set vals : Fin 6 → ZMod q := ![a, b, c, f, g, h]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun raw _ => ?_
  let t₀ : ZMod q := (h - f * g) * (c - a * b)⁻¹
  refine (Cslib.Probability.PMF.bind_apply_le_add_const_on_support
      (PMF.uniformOfFintype (ZMod q)) (g := fun t => PMF.pure (decide (t = t₀))) true
      (c := 2 / (q : ℝ≥0∞)) fun t _ => ?_).trans_eq ?_
  · set δ := adv.openShift (raw.toView t)
    set honestTau := raw.honestTauShares t ((t * vals 0 - vals 3) + δ.1) ((vals 1 - vals 4) + δ.2)
    set δτ := adv.tauShift (raw.toView t) honestTau
    by_cases ht : t = t₀
    · simpa only [ht, decide_true, PMF.pure_apply_self] using (PMF.coe_le_one _ _).trans le_self_add
    · simp only [ht, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      by_cases hτ : shiftedTauSecret t vals δ.1 δ.2 + δτ = 0
      · have herr : (![δ.1, δ.2, δτ] : Fin 3 → ZMod q) ≠ 0 := fun hz => by
          have ⟨h1, h2, h3⟩ : δ.1 = 0 ∧ δ.2 = 0 ∧ δτ = 0 := by
            simpa [funext_iff, Fin.forall_fin_succ] using hz
          exact ht ((sacrificeTau_eq_zero_iff habc t).mp <| by
            rw [← hτ]; simp only [shiftedTauSecret, vals, tau, rho, h1, h2, h3, add_zero]; rfl)
        have hpred : ∀ alpha w, rawSacrificePred vals adv raw t alpha w =
            decide (alpha * linearCombAddHom ![δ.1, δ.2, δτ] w =
              adv.macShift (raw.toView t) honestTau w) :=
          fun _ _ => decide_eq_decide.mpr (and_iff_right hτ)
        simpa only [macCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
          ProbComp.eval_pure, hpred] using
          eval_macCheckSoundnessGame_le herr (adv.macShift (raw.toView t) honestTau)
      · have hfalse : ∀ alpha w, rawSacrificePred vals adv raw t alpha w = false := fun _ _ =>
          decide_eq_false fun hc => hτ hc.1
        simp only [hfalse, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · simp only [PMF.bind_apply, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, mul_ite,
      mul_one, mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply, ZMod.card,
      div_eq_mul_inv (2 : ℝ≥0∞), div_eq_mul_inv (3 : ℝ≥0∞)]
    rw [show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]

/-- Concrete SPDZ MAC-authenticated triple sacrificing game for coalition `I n`: samples a fresh
uniform MAC key `α ← $ᵗ ZMod (q n)`, uniform additive key shares, and randomized authenticated
shares of `(a n, b n, c n)` and `(f n, g n, h n)` via `SPDZ.sampleAuthShare`, draws uniform
challenge `t`, passes coalition `I n`'s key/value/MAC shares together with `t` and honest parties'
broadcast opening shares of `ρ`, `σ`, and `τ` to `A n`, and accepts iff opened `τ' = 0` and batch
`MACCheck` on `(ρ', σ', τ')` succeeds. -/
noncomputable def authSacrificeGame (q m : ℕ → ℕ) [∀ n, NeZero (q n)]
    (I : ∀ n, Finset (Fin (m n)))
    (a b c f g h : ∀ n, ZMod (q n))
    (A : ∀ n, ProbComp (AuthSacrificeAdversary (q n) (m n) (I n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let adv ← A n
    authSacrificeCheckExec (q n) (m n) (I n) (a n) (b n) (c n) (f n) (g n) (h n) adv

/-- **Concrete `3 / q` soundness for SPDZ MAC-authenticated triple sacrificing:** for any prime
family `q`, proper corrupt coalition `I n ≠ Finset.univ`, invalid candidate triple
`a n * b n ≠ c n`, arbitrary auxiliary triple `(f n, g n, h n)`, and arbitrary `{Within}`, every
adaptive coalition adversary succeeds in `authSacrificeGame` with probability at most
`(3 : ℝ≥0) / q n`. -/
theorem authSacrifice_succWithin {Resource : Type*}
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (I : ∀ n, Finset (Fin (m n))) (hI : ∀ n, I n ≠ Finset.univ)
    (a b c f g h : ∀ n, ZMod (q n)) (habc : ∀ n, a n * b n ≠ c n)
    (Within : ℕ → Resource →
      (∀ n, ProbComp (AuthSacrificeAdversary (q n) (m n) (I n))) → Prop) :
    Game.SuccWithin (authSacrificeGame q m I a b c f g h) Within
      (fun n _ => (3 : ℝ≥0) / q n) := by
  intro n _ A _
  have hle : (authSacrificeGame q m I a b c f g h A n) true ≤ 3 / (q n : ℝ≥0∞) := by
    simp only [authSacrificeGame, ProbComp.eval_bind]
    exact Cslib.Probability.PMF.bind_apply_le_on_support _ fun adv _ =>
      eval_authSacrificeCheckExec_true_le (I n) (hI n) (habc n) (f n) (g n) (h n) adv
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Honest (zero-shift) adversary for `authSacrificeGame`: adds `0` to `(ρ, σ)`, `τ`, and the
`MACCheck` residual sum. -/
@[expose] def authSacrificeHonestAdv (q m : ℕ → ℕ) (I : ∀ n, Finset (Fin (m n))) :
    ∀ n, ProbComp (AuthSacrificeAdversary (q n) (m n) (I n)) :=
  fun _ => pure
    { openShift := fun _ => (0, 0)
      tauShift := fun _ _ => 0
      macShift := fun _ _ _ => 0 }

private theorem eval_authSacrificeCheckExec_honest {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (a b c f g h : ZMod q) :
    ProbComp.eval (authSacrificeCheckExec q m I a b c f g h
        { openShift := fun _ => (0, 0), tauShift := fun _ _ => 0, macShift := fun _ _ _ => 0 }) =
      ProbComp.eval (sacrificeCheckGame q a b c f g h) := by
  simp only [authSacrificeCheckExec, sacrificeCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine bind_eq_const_of_support _ _ _ fun alpha _ =>
    bind_eq_const_of_support _ _ _ fun keyShares hk =>
    bind_eq_const_of_support _ _ _ fun sh hsh => ?_
  have hkey := (ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk
  simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at hsh
  have hsp : ∀ k : Fin 6, (sh k).Valid alpha ∧ (sh k).secret = ![a, b, c, f, g, h] k := fun k =>
    let h := mem_support_sampleAuthShare alpha (![a, b, c, f, g, h] k) (hsh k); ⟨h.1, h.2.1⟩
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  have hstep (weights : Fin 3 → ZMod q) :
      execSacrificePred (I := I)
          { openShift := fun _ => (0, 0), tauShift := fun _ _ => 0, macShift := fun _ _ _ => 0 }
          keyShares sh t weights = decide (tau t a b c f g h = 0) := by
    rw [execSacrificePred_eq_raw _ hkey hsp t weights]
    simp only [rawSacrificePred, shiftedTauSecret, linearCombAddHom_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, and_true,
      tau, rho]
    rfl
  simp only [hstep, PMF.bind_const]

/-- **Completeness of `authSacrificeGame`:** when both triples are valid (`c n = a n * b n` and
`h n = f n * g n`), honest execution (`authSacrificeHonestAdv`) accepts with probability `1`. -/
theorem succProbability_authSacrificeGame_honest_of_valid (q m : ℕ → ℕ)
    [∀ n, NeZero (q n)] [∀ n, NeZero (m n)] (I : ∀ n, Finset (Fin (m n)))
    (a b c f g h : ∀ n, ZMod (q n)) {n : ℕ}
    (hc : c n = a n * b n) (hh : h n = f n * g n) :
    Game.succProbability
        (authSacrificeGame q m I a b c f g h (authSacrificeHonestAdv q m I) n) = 1 := by
  simp only [Game.succProbability_eq_one_iff, authSacrificeGame, authSacrificeHonestAdv,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    eval_authSacrificeCheckExec_honest (I n) (a n) (b n) (c n) (f n) (g n) (h n),
    eval_sacrificeCheckGame_eq_pure_true_of_valid hc hh]

/-- **Exact `(q n : ℝ≥0)⁻¹` invalid-triple survival:** when `a n * b n ≠ c n` and `q n` is prime,
even honest execution (`authSacrificeHonestAdv`) survives `authSacrificeGame` with exact
probability `(q n : ℝ≥0)⁻¹` (when challenge `t` hits the unique bad challenge). -/
theorem succProbability_authSacrificeGame_honest_of_invalid (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] [∀ n, NeZero (m n)] (I : ∀ n, Finset (Fin (m n)))
    (a b c f g h : ∀ n, ZMod (q n)) {n : ℕ} (habc : a n * b n ≠ c n) :
    Game.succProbability
        (authSacrificeGame q m I a b c f g h (authSacrificeHonestAdv q m I) n) =
      (q n : ℝ≥0)⁻¹ := by
  ennreal_to_nnreal [Game.succProbability, authSacrificeGame, authSacrificeHonestAdv,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    eval_authSacrificeCheckExec_honest (I n) (a n) (b n) (c n) (f n) (g n) (h n)] using
    eval_sacrificeCheckGame_true_eq_inv_of_invalid habc (f n) (g n) (h n)

/-- All-corrupt (`m = 1`, `I = Finset.univ`) key-exposure adversary: reads the global MAC key `α`
directly from `view.corruptKeyShares`, shifts `τ` to `0`, and forges the matching `MACCheck`
residual shift `α * (weights 2 * δτ)`. -/
@[expose] def authSacrificeKeyExposureAdv (q : ℕ → ℕ) :
    ∀ n, ProbComp (AuthSacrificeAdversary (q n) 1 Finset.univ) :=
  fun n =>
    let i0 : (Finset.univ : Finset (Fin 1)) := ⟨0, Finset.mem_univ 0⟩
    let shiftTau (view : AuthSacrificeView (q n) 1 Finset.univ) : ZMod (q n) :=
      -(localSacrificeTau (0 : Fin 1) view.challenge
        (view.challenge * view.corruptCand.aVal i0 - view.corruptSac.aVal i0)
        (view.corruptCand.bVal i0 - view.corruptSac.bVal i0) (view.corruptCand.cVal i0)
        ⟨view.corruptSac.aVal i0, view.corruptSac.bVal i0, view.corruptSac.cVal i0⟩)
    pure
      { openShift := fun _ => (0, 0)
        tauShift := fun view _ => shiftTau view
        macShift := fun view _ weights => view.corruptKeyShares i0 * (weights 2 * shiftTau view) }

/-- **Full-coalition key-exposure attack (`m = 1`, `I = Finset.univ`):** without an honest party,
`authSacrificeKeyExposureAdv` reads `α` directly from its own MAC-key share and passes
`authSacrificeGame` unconditionally with probability `1` (even when `a n * b n ≠ c n`). -/
theorem succProbability_authSacrificeGame_fullCoalition (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (a b c f g h : ∀ n, ZMod (q n)) (n : ℕ) :
    Game.succProbability
        (authSacrificeGame q (fun _ => 1) (fun _ => Finset.univ) a b c f g h
          (authSacrificeKeyExposureAdv q) n) = 1 := by
  simp only [Game.succProbability_eq_one_iff, authSacrificeGame, authSacrificeKeyExposureAdv,
    authSacrificeCheckExec, execSacrificePred, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.pure_bind]
  refine bind_eq_const_of_support _ _ _ fun alpha _ =>
    bind_eq_const_of_support _ _ _ fun keyShares hk =>
    bind_eq_const_of_support _ _ _ fun sh hsh =>
    bind_eq_const_of_support _ _ _ fun t _ =>
    bind_eq_const_of_support _ _ _ fun weights _ => ?_
  have hkey : keyShares 0 = alpha := by
    simpa using (ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk
  have hkeySum : (∑ i : Fin 1, keyShares i) = alpha :=
    (ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk
  simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at hsh
  have hV : ∀ k : Fin 6, (sh k).Valid alpha := fun k =>
    (mem_support_sampleAuthShare alpha (![a n, b n, c n, f n, g n, h n] k) (hsh k)).1
  set sRho := t • sh 0 - sh 3
  set sSigma := sh 1 - sh 4
  set sTau := authSacrificeTau t (sRho.secret + 0) (sSigma.secret + 0) (sh 2) (sh 3) (sh 4) (sh 5)
  have hTau0 : sTau.secret = localSacrificeTau (0 : Fin 1) t
      (t * (sh 0).valShares 0 - (sh 3).valShares 0) ((sh 1).valShares 0 - (sh 4).valShares 0)
      ((sh 2).valShares 0) ⟨(sh 3).valShares 0, (sh 4).valShares 0, (sh 5).valShares 0⟩ := by
    simp only [sTau, AuthShare.secret, Fin.sum_univ_one,
      valShares_authSacrificeTau_eq_localSacrificeTau, add_zero]
    rfl
  have hTauV : sTau.Valid alpha :=
    valid_authSacrificeTau t (sRho.secret + 0) (sSigma.secret + 0) (hV 2) (hV 3) (hV 4) (hV 5)
  have hmac := sum_checkResidual_sacrifice_iff 0 0 (-sTau.secret)
    (alpha * (weights 2 * -sTau.secret)) keyShares weights (((hV 0).smul t).sub (hV 3))
    ((hV 1).sub (hV 4)) hTauV hkeySum
  have hok : decide (sTau.secret + -sTau.secret = 0 ∧
      (∑ i : Fin 1, checkResidual (sacrificePartyCheckInput sRho sSigma sTau (sRho.secret + 0)
        (sSigma.secret + 0) (sTau.secret + -sTau.secret) keyShares weights i)) +
        alpha * (weights 2 * -sTau.secret) = 0) = true := by
    refine decide_eq_true ⟨add_neg_cancel _, hmac.mpr ?_⟩
    simp [linearCombAddHom_apply, Fin.sum_univ_three]
  simpa only [Finset.restrict, AuthTriple.restrict, hkey, hTau0] using congrArg PMF.pure hok

end Cslib.Crypto.Protocols.MPC.Sacrifice
