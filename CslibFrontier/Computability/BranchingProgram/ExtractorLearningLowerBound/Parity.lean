/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.L2Extractor
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Learning Memory-Sample Lower Bounds on Read-Once Branching Programs

Connects second-moment extractors to `IsL2Extractor` via Markov's inequality
(`IsSecondMomentExtractor.toL2Extractor`), verifies that inner product modulo two is a
second-moment extractor via Parseval's identity (`isSecondMomentExtractor_dotProduct`), establishes
the unconditional query-bit bound (`learningSuccProb_le_two_pow_div_card`), and specializes
`learningSuccProb_le_of_isL2Extractor` to prove the fixed-constant (`c = 1 / 400`, `α = 1 / 40`)
[Raz2018, Theorem 1] parity-learning memory-sample lower bound on sample-alphabet
(`parityLearning_memory_sample_lower_bound`) and bit-by-bit
(`readOnceProgram_parityLearning_lower_bound`) read-once branching programs.

## Main definitions

* `Cslib.BranchingPrograms.Learning.encodeSample`, `encodeSampleStream`: canonical bit-stream
  encoding for `ReadOnceProgram (m * (n + 1)) S Bool`.

## Main results

* `Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor.toL2Extractor`: Markov bridge from
  `IsSecondMomentExtractor` to `IsL2Extractor` (`k = 2 * (r_exp - r')`).
* `Cslib.BranchingPrograms.Learning.isSecondMomentExtractor_dotProduct`: inner product modulo two
  satisfies `IsSecondMomentExtractor` via `BitString.sum_sq_sum_mul_signVal_dotProduct`.
* `Cslib.BranchingPrograms.Learning.learningSuccProb_le_two_pow_div_card`: unconditional query-bit
  upper bound `learningSuccProb P guess M ≤ 2 ^ m / |X|`.
* `Cslib.BranchingPrograms.Learning.parityLearning_memory_sample_lower_bound`: fixed-constant
  (`c = 1 / 400`, `α = 1 / 40`) specialization of [Raz2018, Theorem 1] for all `n : ℕ` on
  `ReadOnceProgram m S (BitString n × Bool)`.
* `Cslib.BranchingPrograms.Learning.readOnceProgram_parityLearning_lower_bound`: bit-by-bit
  `ReadOnceProgram (m * (n + 1)) S Bool` specialization via `ReadOnceProgram.blocks`.

## References

* [S. Garg, R. Raz, A. Tal, *Extractor-Based Time-Space Lower Bounds for Learning*][GargRazTal2018]
* [R. Raz, *Fast Learning Requires Good Memory: A Time-Space Lower Bound for Parity
  Learning*][Raz2018]
-/

public section

namespace Cslib.BranchingPrograms.Learning

open Finset Cslib.BitString

/-- **Markov bridge (`IsSecondMomentExtractor` → `IsL2Extractor`)**: every
`(ℓ_def, r_exp)`-second-moment extractor is a `(2 * (r_exp - r'), ℓ_def / 2, r')`-`L₂`-extractor
in the three-parameter sense of [GargRazTal2018, Definition 2.1] for every `r' : ℝ`. -/
theorem IsSecondMomentExtractor.toL2Extractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → Bool} {ℓ_def r_exp : ℝ}
    (hExt : IsSecondMomentExtractor M ℓ_def r_exp) (r' : ℝ) :
    IsL2Extractor M (2 * (r_exp - r')) (ℓ_def / 2) r' := by
  classical
  intro q hq0 hq1 hq2
  have hExt_q := hExt q hq0 hq1 (by rwa [show 2 * (ℓ_def / 2) = ℓ_def by ring] at hq2)
  have hmarkov :
      ((2 : ℝ) ^ (-r')) ^ 2 *
        (#{a : A | (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) ≤
      ∑ a : A, (∑ x : X, q x * signVal (M a x)) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · rw [Nat.cast_one, mul_one]
      conv_rhs => rw [← sq_abs]
      exact pow_le_pow_left₀ (by positivity) ha 2
    · rw [Nat.cast_zero, mul_zero]
      exact sq_nonneg _
  have hdiv :
      (#{a : A | (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) / Fintype.card A ≤
      (2 : ℝ) ^ (-(2 * r_exp)) / ((2 : ℝ) ^ (-r')) ^ 2 := by
    rw [le_div_iff₀' (by positivity), ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hmarkov (Nat.cast_nonneg _)).trans hExt_q
  exact hdiv.trans_eq (by real_log)

/-- **Hadamard second-moment extractor**: for every `n : ℕ` and `c : ℝ`, inner product modulo two
`fun a x : BitString n => a ⬝ᵥ x` satisfies `IsSecondMomentExtractor` with collision-entropy
deficit `c * n` and second-moment exponent `(1 - c) * n / 2`, via Parseval's identity
(`BitString.sum_sq_sum_mul_signVal_dotProduct`). -/
theorem isSecondMomentExtractor_dotProduct (n : ℕ) (c : ℝ) :
    IsSecondMomentExtractor (fun a x : BitString n => a ⬝ᵥ x) (c * n) ((1 - c) * n / 2) := by
  intro q _ _ hq2
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hparseval :
      ∑ a : BitString n, (∑ x : BitString n, q x * signVal (a ⬝ᵥ x)) ^ 2 =
        (2 : ℝ) ^ n * ∑ x : BitString n, q x ^ 2 := by
    have hcomm (a : BitString n) :
        (∑ x : BitString n, q x * signVal (a ⬝ᵥ x)) ^ 2 =
          (∑ x : BitString n, q x * signVal (x ⬝ᵥ a)) ^ 2 := by
      simp_rw [dotProduct_comm a]
    simp_rw [hcomm]
    simpa only [Fintype.card_fin] using sum_sq_sum_mul_signVal_dotProduct q
  rw [hparseval, hcard, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
  rw [hcard] at hq2
  exact hq2.trans_eq (by real_log)

private theorem learningSuccProb_le_of_card_le {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) {c : ℕ}
    (hcard_le :
      #{p : X × (Fin m → A) | guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} ≤
      Fintype.card (Fin m → A) * c) :
    learningSuccProb P guess M ≤ (c : ℝ) / Fintype.card X := by
  have hA_pos : (0 : ℝ) < Fintype.card (Fin m → A) := Nat.cast_pos.mpr Fintype.card_pos
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  unfold learningSuccProb
  rw [Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (mul_pos hX_pos hA_pos) hX_pos]
  cast_nlinarith [hcard_le]

/-- **Query-bit upper bound**: after `m` single-bit answers `M (samples i) x`, any
`ReadOnceProgram m S (A × Bool)` with final-state decoder `guess : S → X` (of arbitrary width)
achieves success probability at most `2 ^ m / |X|`. -/
theorem learningSuccProb_le_two_pow_div_card {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) :
    learningSuccProb P guess M ≤ (2 : ℝ) ^ m / Fintype.card X := by
  have hfiber (samples : Fin m → A) :
      #{x : X | guess (P.finalState fun i => (samples i, M (samples i) x)) = x} ≤ 2 ^ m := by
    have hinj : Set.InjOn (fun x (i : Fin m) => M (samples i) x)
        (↑({x : X | guess (P.finalState fun i => (samples i, M (samples i) x)) = x} :
          Finset X)) := by
      intro x hx y hy hEq
      have hword : (fun i : Fin m => (samples i, M (samples i) x)) =
          fun i : Fin m => (samples i, M (samples i) y) :=
        funext fun i => Prod.ext rfl (congrFun hEq i)
      rw [← (Finset.mem_filter.mp hx).2, ← (Finset.mem_filter.mp hy).2, hword]
    simpa [Fintype.card_bool, Fintype.card_fin] using
      Finset.card_le_card_of_injOn (fun x (i : Fin m) => M (samples i) x)
        (fun _ _ => Finset.mem_univ _) hinj
  have hcard_le :
      #{p : X × (Fin m → A) | guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} ≤
        Fintype.card (Fin m → A) * 2 ^ m := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    exact (Finset.sum_le_sum fun s _ => (Finset.card_filter _ _).symm.trans_le (hfiber s)).trans_eq
      (by simp)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using learningSuccProb_le_of_card_le P guess M hcard_le

private theorem learningSuccProb_le_inv_card_of_subsingleton {m : ℕ} {S A X : Type*}
    [Subsingleton S] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) :
    learningSuccProb P guess M ≤ 1 / Fintype.card X := by
  have hinj : Set.InjOn (fun p : X × (Fin m → A) => p.2)
      (↑({p : X × (Fin m → A) |
        guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} :
        Finset (X × (Fin m → A)))) := by
    intro p hp q hq hEq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    rw [Subsingleton.elim (P.finalState _) P.start] at hp' hq'
    exact Prod.ext (hp'.symm.trans hq') hEq
  have hcard_le :
      #{p : X × (Fin m → A) | guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} ≤
      Fintype.card (Fin m → A) * 1 := by
    rw [mul_one]
    exact (Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) hinj).trans_eq
      Finset.card_univ
  simpa only [Nat.cast_one] using learningSuccProb_le_of_card_le P guess M hcard_le

private theorem parityLearning_lt_twenty_le {n m : ℕ} {S : Type*} [Fintype S]
    (hn20 : n < 20) (P : ReadOnceProgram m S (BitString n × Bool)) (guess : S → BitString n)
    (hS_lt : (Fintype.card S : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400)) :
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) ≤ (2 : ℝ) ^ (-(n : ℝ) / 40) := by
  have hsq_lt : (n : ℝ) ^ 2 / 400 < 1 := by
    have hn_lt : (n : ℝ) < 20 := by cast_linarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h2_lt : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) < 2 := by real_log
  have hS_le1 : Fintype.card S ≤ 1 := by
    have hlt2 : Fintype.card S < 2 := by exact_mod_cast (hS_lt.trans h2_lt)
    omega
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS_le1
  have hle := learningSuccProb_le_inv_card_of_subsingleton P guess (fun a x => a ⬝ᵥ x)
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hle
  exact hle.trans (by real_log)

private theorem parityLearning_small_n_le {n m : ℕ} {S : Type*}
    (hn : 20 ≤ n) (hn100 : n < 100) (P : ReadOnceProgram m S (BitString n × Bool))
    (guess : S → BitString n) (hm_lt : (m : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 40)) :
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) ≤ (2 : ℝ) ^ (-(n : ℝ) / 40) := by
  have h25 : (2 : ℝ) ^ ((n : ℝ) / 40) < (2 : ℝ) ^ (5 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by cast_linarith)
  have hsq : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 < (6 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hm6 : (m : ℝ) < 6 := hm_lt.trans (h25.trans (by nlinarith))
  have hm_le5 : m ≤ 5 := by
    have : m < 6 := by exact_mod_cast hm6
    omega
  have hqb := learningSuccProb_le_two_pow_div_card P guess (fun a x => a ⬝ᵥ x)
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hqb
  have hm5 : (m : ℝ) ≤ 5 := by cast_linarith
  have hn20 : (20 : ℝ) ≤ n := by cast_linarith
  exact hqb.trans (by real_log)

/-- **Parity learning `Ω(n²)`-memory vs. `2 ^ Ω(n)`-sample lower bound** (fixed-constant
specialization `c = 1 / 400`, `α = 1 / 40` of [Raz2018, Theorem 1]): for every `n : ℕ`, any
sample-alphabet read-once branching program `P : ReadOnceProgram m S (BitString n × Bool)` with
final-state decoder `guess : S → BitString n` learning `BitString` inner product modulo two with
success probability strictly greater than `2 ^ (-n / 40)` satisfies either
`Fintype.card S ≥ 2 ^ (n ^ 2 / 400)` (`Ω(n²)` bits of memory) or `m ≥ 2 ^ (n / 40)` samples. -/
theorem parityLearning_memory_sample_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (P : ReadOnceProgram m S (BitString n × Bool)) (guess : S → BitString n)
    (hsucc : (2 : ℝ) ^ (-(n : ℝ) / 40) < learningSuccProb P guess (fun a x => a ⬝ᵥ x)) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) ≤ Fintype.card S ∨ (2 : ℝ) ^ ((n : ℝ) / 40) ≤ m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hS_lt, hm_lt⟩ := hcon
  by_cases hn20 : n < 20
  · linarith [parityLearning_lt_twenty_le hn20 P guess hS_lt]
  by_cases hn100 : n < 100
  · linarith [parityLearning_small_n_le (not_lt.mp hn20) hn100 P guess hm_lt]
  · have hn_ge : (100 : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn100
    have hExt : IsL2Extractor (fun a x : BitString n => a ⬝ᵥ x) (n / 4) (n / 4) (n / 8) := by
      have h := (isSecondMomentExtractor_dotProduct n (1 / 2)).toL2Extractor (n / 8)
      rwa [show 2 * ((1 - 1 / 2) * (n : ℝ) / 2 - n / 8) = n / 4 by ring,
        show 1 / 2 * (n : ℝ) / 2 = n / 4 by ring] at h
    have hm' : (m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 40 + 2) :=
      hm_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hS' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (1 / 16 * ((n : ℝ) / 4) * ((n : ℝ) / 4)) :=
      hS_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hgap : (4 : ℝ) / ((1 / 2) ^ 2 - 1 / 16) ≤ n / 4 := by
      norm_num
      linarith
    have hbd := learningSuccProb_le_of_isL2Extractor hExt (γ := 1 / 2) (c := 1 / 16)
      (by norm_num) (by norm_num) hgap hgap (by linarith) (by linarith) (by linarith)
      P guess hm' hS'
    have heq : 4 * (2 : ℝ) ^ (-((n : ℝ) / 40 + 2)) = (2 : ℝ) ^ (-(n : ℝ) / 40) := by real_log
    linarith

/-! ### Bit-by-bit `ReadOnceProgram` specialization via `ReadOnceProgram.blocks` -/

/-- Canonical `(n + 1)`-bit encoding of one labeled parity sample `(a, b) : BitString n × Bool`:
the `n` bits of `a` followed by the label bit `b`. -/
@[expose] def encodeSample {n : ℕ} (a : BitString n) (b : Bool) : BitString (n + 1) :=
  Fin.snoc a b

/-- Canonical `(m * (n + 1))`-bit stream encoding `m` sequential labeled samples
`(samples j, M (samples j) x)` for a `ReadOnceProgram (m * (n + 1)) S Bool`. -/
@[expose] def encodeSampleStream {n m : ℕ} (M : BitString n → BitString n → Bool)
    (x : BitString n) (samples : Fin m → BitString n) : BitString (m * (n + 1)) :=
  BitString.blocksEquiv.symm fun j => encodeSample (samples j) (M (samples j) x)

/-- Regroup a bit-by-bit `ReadOnceProgram (m * (n + 1)) S Bool` into a sample-alphabet
`ReadOnceProgram m S (BitString n × Bool)` of identical width via `ReadOnceProgram.blocks`. -/
private def ofBitStream {n m : ℕ} {S : Type*}
    (P : ReadOnceProgram (m * (n + 1)) S Bool) :
    ReadOnceProgram m S (BitString n × Bool) where
  start := P.blocks.start
  step i s ab := P.blocks.step i s (encodeSample ab.1 ab.2)
  accept := P.blocks.accept

private theorem finalState_ofBitStream {n m : ℕ} {S : Type*}
    (P : ReadOnceProgram (m * (n + 1)) S Bool) (M : BitString n → BitString n → Bool)
    (x : BitString n) (samples : Fin m → BitString n) :
    (ofBitStream P).finalState (fun j => (samples j, M (samples j) x)) =
      P.finalState (encodeSampleStream M x samples) := by
  rw [encodeSampleStream, ← P.finalState_blocks]
  rfl

/-- **Bit-by-bit `ReadOnceProgram` parity-learning lower bound** (fixed-constant specialization
`c = 1 / 400`, `α = 1 / 40` of [Raz2018, Theorem 1] via `ReadOnceProgram.blocks`): for every
`n : ℕ`, any bit-alphabet `ReadOnceProgram (m * (n + 1)) S Bool` whose final state decodes via
`guess : S → BitString n` to recover a uniformly random secret `x : BitString n` from
`encodeSampleStream (· ⬝ᵥ ·) x samples` with probability `> 2 ^ (-n / 40)` satisfies either
`Fintype.card S ≥ 2 ^ (n ^ 2 / 400)` or `m ≥ 2 ^ (n / 40)`. -/
theorem readOnceProgram_parityLearning_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (P : ReadOnceProgram (m * (n + 1)) S Bool) (guess : S → BitString n)
    (hsucc : (2 : ℝ) ^ (-(n : ℝ) / 40) <
      (#{p : BitString n × (Fin m → BitString n) |
        guess (P.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x) p.1 p.2)) = p.1} : ℝ) /
      (Fintype.card (BitString n × (Fin m → BitString n)) : ℝ)) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) ≤ Fintype.card S ∨ (2 : ℝ) ^ ((n : ℝ) / 40) ≤ m := by
  have hset :
      Finset.univ.filter (fun p : BitString n × (Fin m → BitString n) =>
        guess ((ofBitStream P).finalState fun i => (p.2 i, p.2 i ⬝ᵥ p.1)) = p.1) =
      Finset.univ.filter (fun p : BitString n × (Fin m → BitString n) =>
        guess (P.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x) p.1 p.2)) = p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, finalState_ofBitStream]
  have hsucc' : (2 : ℝ) ^ (-(n : ℝ) / 40) <
      learningSuccProb (ofBitStream P) guess (fun a x => a ⬝ᵥ x) := by
    unfold learningSuccProb
    rwa [hset]
  exact parityLearning_memory_sample_lower_bound (ofBitStream P) guess hsucc'

end Cslib.BranchingPrograms.Learning
