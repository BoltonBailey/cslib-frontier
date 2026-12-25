/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.UHF.Finite
public import CslibFrontier.Crypto.Primitives.UHF.PolynomialPrediction
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete universal-hash bounds and boundary refutations

This module lifts the finite universal-hash results in
`CslibFrontier.Crypto.Primitives.UHF.Finite` and `.PolynomialPrediction` into
`Game.SuccWithin`, together with genuine concrete threshold and pigeonhole refutations.
For certified asymptotic computational UHF reductions, see
`CslibFrontier.Crypto.Primitives.UHF.Computational`.

## Main results

* `Cslib.Crypto.UHF.succWithin_multiQueryExperiment`: multi-query `ε`-UHF concrete bound
  `Nat.choose (Q n r) 2 * ε n` ([BonehShoup2023], Section 7.1.1, p. 254).
* `Cslib.Crypto.UHF.not_succWithin_collisionExperiment_of_exists_gt`: exhaustive-search threshold
  refutation via `bestCollisionGuess_wins` ([BonehShoup2023], Exercise 7.3, p. 277).
* `Cslib.Crypto.UHF.not_succWithin_multiQueryExperiment_of_pigeonhole`: digest-cardinality
  pigeonhole refutation.
* `Cslib.Crypto.UHF.not_succWithin_predictionExperiment_xpolyHash`: `xpolyHash` prediction break
  ([BonehShoup2023], Exercise 7.29, p. 285).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 7.1 and 7.1.1 (pp. 252-255), Section 7.4 (pp. 266-273; DUF definition and Lemma 7.8 on
  pp. 268-269), and Exercises 7.3 (p. 277) and 7.29 (p. 285).
-/

public section

namespace Cslib.Crypto.UHF

open Cslib.Probability
open scoped ENNReal NNReal

section ConcreteBounds

/-- Concrete multi-query `Game.SuccWithin` bound for `ε`-universal hashes (`IsUniversalHash` with
uniform finite keys, [BonehShoup2023], Section 7.1.1, p. 254): every adversary supported on lists
of length at most `Q n r` wins `multiQueryExperiment` with probability at most
`(Nat.choose (Q n r) 2 : ℝ≥0) * ε n`. -/
theorem succWithin_multiQueryExperiment {K M Y : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (H : ∀ n, K n → M n → Y n) (ε : ℕ → ℝ≥0)
    (hH : ∀ n, IsUniversalHash (PMF.uniformOfFintype (K n)) (H n) (ε n))
    {Within : ℕ → Resource → (∀ n, ProbComp (List (M n))) → Prop}
    (Q : ℕ → Resource → ℕ)
    (hQ : ∀ n r A, Within n r A → ∀ ms ∈ (ProbComp.eval (A n)).support, ms.length ≤ Q n r) :
    Game.SuccWithin
      (fun (A : ∀ n, ProbComp (List (M n))) n => ProbComp.eval (multiQueryExperiment (H n) (A n)))
      Within (fun n r => (Nat.choose (Q n r) 2 : ℝ≥0) * ε n) := by
  intro n r A hw
  ennreal_to_nnreal [Game.succProbability] using eval_multiQueryExperiment_le (hH n) (hQ n r A hw)

end ConcreteBounds

section Refutations

/-- **Exercise 7.3 threshold refutation** ([BonehShoup2023], v0.6, Exercise 7.3, p. 277): if
`messages` enumerates `M n₀` and some distinct pair `(m, m')` collides with probability strictly
above `ε n₀ r₀`, exhaustive search `bestCollisionGuess` yields a pure guess at `n₀` witnessing
`¬ Game.SuccWithin` for any admitted adversary extension `A` with `A n₀ = pure guess`. -/
theorem not_succWithin_collisionExperiment_of_exists_gt {K M Y : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (H : ∀ n, K n → M n → Y n)
    (Within : ℕ → Resource → (∀ n, ProbComp (CollisionGuess (M n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (messages : List (M n₀))
    (complete : ∀ m : M n₀, m ∈ messages) {m m' : M n₀} (hne : m ≠ m')
    (hgt : (ε n₀ r₀ : ℝ≥0∞) <
      (PMF.uniformOfFintype (K n₀)).toOuterMeasure {k | H n₀ k m = H n₀ k m'})
    (hw : ∀ guess : CollisionGuess (M n₀),
      bestCollisionGuess (H n₀) messages = some guess →
      ∃ A : ∀ n, ProbComp (CollisionGuess (M n)), A n₀ = pure guess ∧ Within n₀ r₀ A) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, ProbComp (CollisionGuess (M n))) n =>
        ProbComp.eval (collisionExperiment (H n) (A n)))
      Within ε := by
  intro hsucc
  obtain ⟨guess, hbest, hwin⟩ := bestCollisionGuess_wins (H n₀) messages complete hne hgt
  obtain ⟨A, hA0, hAw⟩ := hw guess hbest
  have hlt : ε n₀ r₀ <
      Game.succProbability (ProbComp.eval (collisionExperiment (H n₀) (A n₀))) := by
    rw [Game.succProbability, ← ENNReal.coe_lt_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
    simpa [hA0] using hwin
  exact not_le_of_gt hlt (hsucc n₀ r₀ A hAw)

/-- **Digest-cardinality pigeonhole refutation:** when `messages : List (M n₀)` is `Nodup` and
longer than `Fintype.card (Y n₀)`, any adversary `A` with `A n₀ = pure messages` wins
`multiQueryExperiment (H n₀)` with probability `1`, refuting `Game.SuccWithin` for every
`ε n₀ r₀ < 1`. -/
theorem not_succWithin_multiQueryExperiment_of_pigeonhole {K M Y : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)] {n₀ : ℕ} [Fintype (Y n₀)]
    (H : ∀ n, K n → M n → Y n)
    (Within : ℕ → Resource → (∀ n, ProbComp (List (M n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {r₀ : Resource} (messages : List (M n₀))
    (hnodup : messages.Nodup) (hlt : Fintype.card (Y n₀) < messages.length)
    (A : ∀ n, ProbComp (List (M n))) (hA : A n₀ = pure messages) (hw : Within n₀ r₀ A)
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, ProbComp (List (M n))) n => ProbComp.eval (multiQueryExperiment (H n) (A n)))
      Within ε := by
  intro hsucc
  have hcol : ∀ k : K n₀,
      ∃ m ∈ messages, ∃ m' ∈ messages, m ≠ m' ∧ H n₀ k m = H n₀ k m' := by
    intro k
    have hcard : Fintype.card (Y n₀) < Fintype.card (Fin messages.length) := by
      simpa [Fintype.card_fin] using hlt
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun idx : Fin messages.length => H n₀ k messages[idx])
        hcard
    refine ⟨messages[i], List.getElem_mem _, messages[j], List.getElem_mem _, ?_, heq⟩
    exact fun h => hij (Fin.ext (hnodup.getElem_inj_iff.mp h))
  have h1 : Game.succProbability (ProbComp.eval (multiQueryExperiment (H n₀) (A n₀))) = 1 := by
    rw [hA, multiQueryExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact Game.succProbability_bind_eq_of_support _ fun k _ =>
      Game.succProbability_eq_one_iff.mpr (by rw [ProbComp.eval_pure, decide_eq_true (hcol k)])
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ r₀ A hw)

/-- **Exercise 7.29 break on `xpolyHash`** ([BonehShoup2023], v0.6, Exercise 7.29, p. 285): when
one-block messages are allowed (`1 ≤ ℓ`), `xpolyPrediction hℓ` wins `predictionExperiment` against
`xpolyHash` over any finite field `F n₀` with probability `1`, refuting `Game.SuccWithin` for every
`ε n₀ r₀ < 1`. -/
theorem not_succWithin_predictionExperiment_xpolyHash {F : ℕ → Type} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (Within : ℕ → Resource →
      (∀ n, PredictionAdversary {m : List (F n) // m.length ≤ ℓ} (F n) Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (fun n => xpolyPrediction (F := F n) hℓ)) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ n, PredictionAdversary {m : List (F n) // m.length ≤ ℓ} (F n) Unit) n =>
        ProbComp.eval
          (predictionExperiment (fun k m => xpolyHash k m.val) (A n)))
      Within ε := by
  intro hsucc
  have h1 : Game.succProbability (ProbComp.eval
      (predictionExperiment (fun k (m : {m : List (F n₀) // m.length ≤ ℓ}) => xpolyHash k m.val)
        (xpolyPrediction hℓ))) = 1 :=
    Game.succProbability_eq_iff_apply_true_eq.mpr (eval_predictionExperiment_xpolyHash hℓ)
  exact not_le_of_gt hε (h1 ▸ hsucc n₀ r₀ (fun n => xpolyPrediction (F := F n) hℓ) hw)

end Refutations

end Cslib.Crypto.UHF
