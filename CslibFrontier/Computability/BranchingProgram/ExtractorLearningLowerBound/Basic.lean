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
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.RealLog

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

open Finset Cslib.BitString Cslib.Probability

private theorem sum_uniformOfFintype_toReal_sq (α : Type*) [Fintype α] [Nonempty α] :
    ∑ x : α, ((PMF.uniformOfFintype α) x).toReal ^ 2 = (Fintype.card α : ℝ)⁻¹ := by
  simp [sq]

/-- Success probability of a read-once branching program `P : ReadOnceProgram m S (A × Bool)`
equipped with a final-state decoder `guess : S → X` learning a uniformly random secret `x : X`
from `m` independent uniformly random labeled samples `(a_i, M a_i x)` over nonempty finite spaces
`A` and `X`. -/
noncomputable def learningSuccProb {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) : ℝ :=
  ∑ p : X × (Fin m → A),
    ((PMF.uniformOfFintype (X × (Fin m → A))) p).toReal *
      if guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1 then 1 else 0

/-- `learningSuccProb` as the fraction of `(x, samples)` pairs on which `guess` recovers `x`. -/
theorem learningSuccProb_eq {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) :
    learningSuccProb P guess M =
      (#{p : X × (Fin m → A) |
        guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} : ℝ) /
        (Fintype.card (X × (Fin m → A)) : ℝ) := by
  rw [learningSuccProb, Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
  simp only [Finset.sum_boole]

open Classical in
/-- Three-parameter `(k, ℓ)`-`L₂`-extractor with error `2 ^ (-r)` ([GargRazTal2018, Definition
2.1], written in probability-distribution form via `q x = f x / ∑ y, f y`) over nonempty finite
spaces `A` and `X`: for every probability distribution `q : X → ℝ` with collision probability
`∑ x, q x ^ 2 ≤ 2 ^ (2 * ℓ) / |X|` (equivalently `‖f‖₂ / ‖f‖₁ ≤ 2 ^ ℓ` under uniform-expectation
norms `‖f‖_p = (𝔼_x |f x| ^ p) ^ (1 / p)`), at most `2 ^ (-k) * |A|` rows `a : A` satisfy
`|∑ x, q x * signVal (M a x)| ≥ 2 ^ (-r)`.

The full three-parameter `Ω(k * ℓ)`-memory / `2 ^ Ω(r)`-sample lower bound of
[GargRazTal2018, Theorem 1] is proved in `learningSuccProb_le_of_isL2Extractor`. -/
def IsL2Extractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] (M : A → X → Bool) (k ℓ r : ℝ) : Prop :=
  ∀ q : X → ℝ,
    (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
    (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ) * ∑ x : X, ((PMF.uniformOfFintype X) x).toReal ^ 2) →
    ∑ a : A, ((PMF.uniformOfFintype A) a).toReal *
      (if (2 : ℝ) ^ (-r) ≤ |∑ x : X, q x * signVal (M a x)| then 1 else 0) ≤
      (2 : ℝ) ^ (-k)

open Classical in
/-- Sum-over-cardinality characterization of `IsL2Extractor`. -/
theorem isL2Extractor_iff {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → Bool} {k ℓ r : ℝ} :
    IsL2Extractor M k ℓ r ↔
      ∀ q : X → ℝ,
        (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
        (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ) / Fintype.card X) →
        (#{a : A | (2 : ℝ) ^ (-r) ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) / Fintype.card A ≤
          (2 : ℝ) ^ (-k) := by
  simp only [IsL2Extractor, sum_uniformOfFintype_toReal_sq, ← div_eq_mul_inv,
    Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Finset.sum_boole]

/-- **Domain-size lower bound for `L₂`-extractors**: every `(k', ℓ')`-`L₂`-extractor with error
`2 ^ (-r')` and parameters `0 < k'`, `0 ≤ r'` satisfies `2 ^ (2 * ℓ') < |X|` (in particular
`ℓ' < log₂ |X| / 2`), obtained by evaluating `IsL2Extractor` on a point-mass distribution. -/
theorem IsL2Extractor.two_pow_two_mul_lt_card {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → Bool} {k' ℓ' r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hk' : 0 < k') (hr' : 0 ≤ r') :
    (2 : ℝ) ^ (2 * ℓ') < Fintype.card X := by
  classical
  by_contra! hle
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hbd := isL2Extractor_iff.mp hExt (fun x => if x = x₀ then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (by simp)
    (by simpa [apply_ite (· ^ 2), le_div_iff₀ hXpos])
  have hall (a : A) : (2 : ℝ) ^ (-r') ≤
      |∑ x : X, (if x = x₀ then (1 : ℝ) else 0) * signVal (M a x)| := by
    simpa [ite_mul, abs_signVal] using (by real_log : (2 : ℝ) ^ (-r') ≤ 1)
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
def IsSecondMomentExtractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] (M : A → X → Bool) (ℓ_def r_exp : ℝ) : Prop :=
  ∀ q : X → ℝ,
    (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
    (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ ℓ_def * ∑ x : X, ((PMF.uniformOfFintype X) x).toReal ^ 2) →
    ∑ a : A, ((PMF.uniformOfFintype A) a).toReal * (∑ x : X, q x * signVal (M a x)) ^ 2 ≤
      (2 : ℝ) ^ (-(2 * r_exp))

/-- Sum-over-cardinality characterization of `IsSecondMomentExtractor`. -/
theorem isSecondMomentExtractor_iff {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → Bool} {ℓ_def r_exp : ℝ} :
    IsSecondMomentExtractor M ℓ_def r_exp ↔
      ∀ q : X → ℝ,
        (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
        (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X) →
        (∑ a : A, (∑ x : X, q x * signVal (M a x)) ^ 2) / Fintype.card A ≤
          (2 : ℝ) ^ (-(2 * r_exp)) := by
  simp only [IsSecondMomentExtractor, sum_uniformOfFintype_toReal_sq, ← div_eq_mul_inv,
    Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]

end Cslib.BranchingPrograms.Learning
