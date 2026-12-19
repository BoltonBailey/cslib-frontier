/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.NormNum

/-!
# Read-Once Learner Model, `L₂`-Extractors, and Second-Moment Extractors

Defines the sample-level read-once branching-program learning success probability
(`learningSuccProb`), three-parameter `L₂`-extractors (`IsL2Extractor`,
[GargRazTal2018, Definition 2.1]), and two-parameter second-moment extractors
(`IsSecondMomentExtractor`), together with the point-mass domain-size bound
`IsL2Extractor.two_pow_two_mul_lt_card`.

## Main definitions

* `Cslib.BranchingPrograms.Learning.learningSuccProb`: success probability of a
  `ReadOnceProgram m S (A × Bool)` with final-state decoder `guess : S → X`.
* `Cslib.BranchingPrograms.Learning.IsL2Extractor`: three-parameter `(k, ℓ, r)`-`L₂`-extractor
  property of [GargRazTal2018, Definition 2.1].
* `Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor`: two-parameter second-moment
  extractor condition, bridged to `IsL2Extractor` by Markov's inequality.

## Main results

* `Cslib.BranchingPrograms.Learning.IsL2Extractor.two_pow_two_mul_lt_card`: point-mass
  domain-size lower bound `2 ^ (2 * ℓ') < |X|` for any `L₂`-extractor with `0 < k'` and `0 ≤ r'`.

## References

* [S. Garg, R. Raz, A. Tal, *Extractor-Based Time-Space Lower Bounds for Learning*][GargRazTal2018]
-/

public section

namespace Cslib.BranchingPrograms.Learning

open Finset Cslib.BitString

/-- Success probability of a read-once branching program `P : ReadOnceProgram m S (A × Bool)`
equipped with a final-state decoder `guess : S → X` learning a uniformly random secret `x : X`
from `m` independent uniformly random labeled samples `(a_i, M a_i x)` over nonempty finite spaces
`A` and `X`. -/
-- Nonemptiness restricts the public domain so division by `Fintype.card` is never `0 / 0`.
@[expose, nolint unusedArguments] noncomputable def learningSuccProb {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) : ℝ :=
  (#{p : X × (Fin m → A) |
    guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} : ℝ) /
    (Fintype.card (X × (Fin m → A)) : ℝ)

open Classical in
/-- Three-parameter `(k, ℓ)`-`L₂`-extractor with error `2 ^ (-r)` ([GargRazTal2018, Definition
2.1], written in probability-distribution form via `q x = f x / ∑ y, f y`) over nonempty finite
spaces `A` and `X`: for every probability distribution `q : X → ℝ` with collision probability
`∑ x, q x ^ 2 ≤ 2 ^ (2 * ℓ) / |X|` (equivalently `‖f‖₂ / ‖f‖₁ ≤ 2 ^ ℓ` under uniform-expectation
norms `‖f‖_p = (𝔼_x |f x| ^ p) ^ (1 / p)`), at most `2 ^ (-k) * |A|` rows `a : A` satisfy
`|∑ x, q x * signVal (M a x)| ≥ 2 ^ (-r)`.

The full three-parameter `Ω(k * ℓ)`-memory / `2 ^ Ω(r)`-sample lower bound of
[GargRazTal2018, Theorem 1] is proved in `learningSuccProb_le_of_isL2Extractor`. -/
-- Nonemptiness restricts the public domain so division by `Fintype.card` is never `0 / 0`.
@[expose, nolint unusedArguments] def IsL2Extractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] (M : A → X → Bool) (k ℓ r : ℝ) : Prop :=
  ∀ q : X → ℝ,
    (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
    (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ) / Fintype.card X) →
    (#{a : A | (2 : ℝ) ^ (-r) ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) / Fintype.card A ≤
      (2 : ℝ) ^ (-k)

/-- **Domain-size lower bound for `L₂`-extractors**: every `(k', ℓ')`-`L₂`-extractor with error
`2 ^ (-r')` and parameters `0 < k'`, `0 ≤ r'` satisfies `2 ^ (2 * ℓ') < |X|` (in particular
`ℓ' < log₂ |X| / 2`), obtained by evaluating `IsL2Extractor` on a point-mass distribution. -/
theorem IsL2Extractor.two_pow_two_mul_lt_card {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → Bool} {k' ℓ' r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hk' : 0 < k') (hr' : 0 ≤ r') :
    (2 : ℝ) ^ (2 * ℓ') < Fintype.card X := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let q : X → ℝ := fun x => if x = x₀ then 1 else 0
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    dsimp only [q]
    split_ifs <;> norm_num
  have hq2 : ∑ x : X, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ') / Fintype.card X := by
    rw [show ∑ x : X, q x ^ 2 = 1 by simp [q, apply_ite (· ^ 2)],
      le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), one_mul]
    exact hle
  have hbd := hExt q hq0 (by simp [q]) hq2
  have hall : ∀ a : A, (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)| := fun a => by
    simp only [q, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      abs_signVal]
    real_log
  rw [Finset.filter_true_of_mem fun a _ => hall a, Finset.card_univ,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hbd
  linarith [show (2 : ℝ) ^ (-k') < 1 by real_log]

/-- Two-parameter second-moment extractor condition over nonempty finite spaces `A` and `X` — a
strictly stronger specialization of the three-parameter `(k, ℓ)`-`L₂`-extractor with error
`2 ^ (-r)` (`IsL2Extractor`, [GargRazTal2018, Definition 2.1]): for every probability distribution
`q : X → ℝ` with collision probability `∑ x, q x ^ 2 ≤ 2 ^ ℓ_def / |X|`, the mean squared signed
bias `(∑ a, (∑ x, q x * signVal (M a x)) ^ 2) / |A|` over uniform `a : A` is at most
`2 ^ (-(2 * r_exp))`.

By Markov's inequality (`IsSecondMomentExtractor.toL2Extractor`), `IsSecondMomentExtractor M
ℓ_def r_exp` implies `IsL2Extractor M (2 * (r_exp - r')) (ℓ_def / 2) r'` for every `r' : ℝ`;
conversely, `IsL2Extractor M k (ℓ_def / 2) r` only bounds the second moment with exponent
roughly `min k (2 * r) / 2`. -/
-- Nonemptiness restricts the public domain so division by `Fintype.card` is never `0 / 0`.
@[expose, nolint unusedArguments] def IsSecondMomentExtractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] (M : A → X → Bool) (ℓ_def r_exp : ℝ) : Prop :=
  ∀ q : X → ℝ,
    (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
    (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X) →
    (∑ a : A, (∑ x : X, q x * signVal (M a x)) ^ 2) / Fintype.card A ≤
      (2 : ℝ) ^ (-(2 * r_exp))

end Cslib.BranchingPrograms.Learning
