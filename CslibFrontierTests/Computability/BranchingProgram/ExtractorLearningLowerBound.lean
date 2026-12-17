/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound
import CslibFrontier.Probability.BitString.Rademacher.Tail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.BranchingProgram.ReadOnceExtractorLowerBound
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Tactic.FinCases

/-!
# Tests for Second-Moment Extractor and Parity-Learning Lower Bounds

Strict-`module` client checks (ordinary `import`, zero `import all`, zero `native_decide`, zero
`sorry`) covering:
* Concrete `n = 1` (`m = 1`, exact `3 / 4` success probability) and `n = 2` (`m = 0`, exact
  `1 / 4 = 2 ^ 0 / 2 ^ 2` tightness) `ReadOnceProgram` learners on inner product modulo two;
* Concrete `IsSecondMomentExtractor` and `IsL2Extractor` (`IsSecondMomentExtractor.toL2Extractor`
  Markov bridge) positive and negative witnesses on `BitString 2`;
* Concrete bit-by-bit `ReadOnceProgram` stream encoding (`encodeSample`, `encodeSampleStream`)
  witness for `n = 1`, `m = 1`;
* Checked rejection witnesses confirming `Empty` sample/secret spaces are excluded by
  `[Nonempty A]` and `[Nonempty X]`;
* Concrete non-vacuous asymmetric `k' ≫ ℓ'` / `k' ≫ r'` witness on the evaluation matrix
  `M (a : BitString 128 → Bool) (x : BitString 128) := a x` (`k' = 2 ^ 35 - 1`, `ℓ' = 32`,
  `r' = 14`, width `2 ^ 131068`, `m = 128 = log₂ |X|`, success probability `≤ 1 / 32`) exercising
  `learningSuccProb_le_of_isL2Extractor` in the memory-constrained regime;
* Concrete `n = 0`, `n = 1`, `n = 20`, and `n = 100` witnesses directly exercising
  `parityLearning_memory_sample_lower_bound` and `readOnceProgram_parityLearning_lower_bound`;
* Concrete non-vacuous witnesses for `card_div_rpow_lt_card_of_isStrongExtractor_factorization`
  (2-bit `Output = BitString 2` at `k = 2`, `ε = 1 / 2 < 3 / 4`),
  `rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce` (source-first `innerProdROP4` at
  `0 < k = 3 ≤ 4`, `ε = 1 / 4 < 1 / 2`), strictness of the `ε < 1 - 1 / |Output|` threshold at
  `ε = 1 / 2`, and `[Nonempty Input]` rejection of `Empty`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.ExtractorLearningLowerBound

open Finset Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.BranchingPrograms.Learning

/-- Helper refuting both disjuncts of the Raz parity-learning lower bound for `S = Unit`, `m = 1`,
and any `n ≥ 1`. -/
private theorem not_unit_memory_or_one_sample {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) ≤ Fintype.card Unit ∨
      (2 : ℝ) ^ ((n : ℝ) / 40) ≤ (1 : ℕ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rintro (hS | hm)
  · rw [Fintype.card_unit, Nat.cast_one] at hS
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) :=
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)
    linarith
  · rw [Nat.cast_one] at hm
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 40) :=
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)
    linarith

/-- Concrete `n = 1`, `m = 1`, width-`2` `ReadOnceProgram 1 Bool (BitString 1 × Bool)` with decoder
`guess` that recovers `x : BitString 1` on `3` of the `4` `(x, a_0)` pairs (`learningSuccProb =
3 / 4`), strictly below the `2 ^ 1 / 2 = 1` query-bit bound. -/
theorem witness_one_bit_learner :
    let P : ReadOnceProgram 1 Bool (BitString 1 × Bool) :=
      { start := false
        step := fun _ s ab => if ab.1 0 then ab.2 else s
        accept := id }
    let guess : Bool → BitString 1 := fun s _ => s
    P.finalState (fun _ => (fun _ => true, (fun _ => true : BitString 1) ⬝ᵥ (fun _ => true))) =
      true ∧
    P.finalState (fun _ => (fun _ => true, (fun _ => true : BitString 1) ⬝ᵥ (fun _ => false))) =
      false ∧
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) = 3 / 4 ∧
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) ≤
      (2 : ℝ) ^ 1 / Fintype.card (BitString 1) := by
  intro P guess
  have hnum : #{p : BitString 1 × (Fin 1 → BitString 1) |
      guess (P.finalState fun i => (p.2 i, (p.2 i) ⬝ᵥ p.1)) = p.1} = 3 := by decide
  have hden : Fintype.card (BitString 1 × (Fin 1 → BitString 1)) = 4 := by decide
  refine ⟨by decide, by decide, ?_, learningSuccProb_le_two_pow_div_card _ _ _⟩
  unfold learningSuccProb
  rw [hnum, hden]
  norm_num

/-- Concrete `n = 2`, `m = 0` trivial `ReadOnceProgram 0 Unit (BitString 2 × Bool)` attaining the
exact `1 / 4 = 2 ^ 0 / 2 ^ 2` query-bit upper bound. -/
theorem witness_zero_sample_tight :
    let P : ReadOnceProgram 0 Unit (BitString 2 × Bool) :=
      { start := ()
        step := fun i => Fin.elim0 i
        accept := fun _ => false }
    let guess : Unit → BitString 2 := fun _ _ => false
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) = 1 / 4 ∧
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) = (2 : ℝ) ^ 0 / Fintype.card (BitString 2) := by
  intro P guess
  have hnum : #{p : BitString 2 × (Fin 0 → BitString 2) |
      guess (P.finalState fun i => (p.2 i, (p.2 i) ⬝ᵥ p.1)) = p.1} = 1 := by decide
  have hden : Fintype.card (BitString 2 × (Fin 0 → BitString 2)) = 4 := by decide
  have hcard : Fintype.card (BitString 2) = 4 := by decide
  have heq : learningSuccProb P guess (fun a x => a ⬝ᵥ x) = 1 / 4 := by
    unfold learningSuccProb
    rw [hnum, hden]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq, hcard]
  norm_num

/-- Concrete `IsSecondMomentExtractor` and `IsSecondMomentExtractor.toL2Extractor` (Markov bridge
to [GargRazTal2018, Definition 2.1]) checks on `BitString 2` at `c = 1 / 2` on the uniform
distribution `q x = 1 / 4`. -/
theorem witness_dotProduct_secondMoment_and_l2 :
    (∑ a : BitString 2,
      (∑ x : BitString 2, ((1 / 4 : ℝ) * signVal (a ⬝ᵥ x))) ^ 2) / Fintype.card (BitString 2) ≤
      (2 : ℝ) ^ (-(2 * ((1 - (1 / 2 : ℝ)) * 2 / 2))) ∧
    (#{a : BitString 2 |
      (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ |∑ x : BitString 2, (1 / 4 : ℝ) * signVal (a ⬝ᵥ x)|} : ℝ) /
      Fintype.card (BitString 2) ≤
      (2 : ℝ) ^ (-(2 * ((1 - (1 / 2 : ℝ)) * 2 / 2 - 1 / 4))) := by
  have hExt := isSecondMomentExtractor_dotProduct 2 (1 / 2)
  have hcard : Fintype.card (BitString 2) = 4 := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  have hq0 : ∀ _ : BitString 2, (0 : ℝ) ≤ 1 / 4 := fun _ => by norm_num
  have hq1 : ∑ _ : BitString 2, (1 / 4 : ℝ) = 1 := by simp [hcard]
  have hq2 : ∑ _ : BitString 2, (1 / 4 : ℝ) ^ 2 ≤
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (2 : ℕ)) / Fintype.card (BitString 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    norm_num
  refine ⟨hExt (fun _ => 1 / 4) hq0 hq1 hq2, ?_⟩
  refine hExt.toL2Extractor (1 / 4) (fun _ => 1 / 4) hq0 hq1 ?_
  simpa only [show 2 * ((1 / 2 : ℝ) * (2 : ℕ) / 2) = (1 / 2 : ℝ) * (2 : ℕ) by ring] using hq2

/-- Negative witness on `BitString 2`: the constant all-`false` matrix fails both
`IsSecondMomentExtractor` and `IsL2Extractor` at `(k, ℓ, r) = (1, 1, 1)` on the uniform
distribution `q x = 1 / 4` (every row has signed bias `1`). -/
theorem witness_constant_matrix_not_extractor :
    ¬ IsSecondMomentExtractor (fun _ _ : BitString 2 => false) 1 1 ∧
    ¬ IsL2Extractor (fun _ _ : BitString 2 => false) 1 1 1 := by
  have hcard : Fintype.card (BitString 2) = 4 := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  have hq0 : ∀ _ : BitString 2, (0 : ℝ) ≤ 1 / 4 := fun _ => by norm_num
  have hq1 : ∑ _ : BitString 2, (1 / 4 : ℝ) = 1 := by simp [hcard]
  have hq2_sm : ∑ _ : BitString 2, (1 / 4 : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (1 : ℝ) / Fintype.card (BitString 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    norm_num
  have hq2_l2 : ∑ _ : BitString 2, (1 / 4 : ℝ) ^ 2 ≤
      (2 : ℝ) ^ (2 * (1 : ℝ)) / Fintype.card (BitString 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    norm_num
  constructor
  · intro h
    have hbd := h (fun _ => 1 / 4) hq0 hq1 hq2_sm
    simp only [signVal_false, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard] at hbd
    norm_num at hbd
  · intro h
    have hbd := h (fun _ => 1 / 4) hq0 hq1 hq2_l2
    have hall : ∀ _a : BitString 2,
        (2 : ℝ) ^ (-(1 : ℝ)) ≤ |∑ _x : BitString 2, (1 / 4 : ℝ) * signVal false| := by
      intro _
      simp only [signVal_false, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      norm_num
    have hfilt : #{a : BitString 2 |
        (2 : ℝ) ^ (-(1 : ℝ)) ≤ |∑ _x : BitString 2, (1 / 4 : ℝ) * signVal false|} = 4 := by
      rw [Finset.filter_true_of_mem fun a _ => hall a, Finset.card_univ, hcard]
    rw [hfilt, hcard] at hbd
    norm_num at hbd

/-- Concrete `encodeSample` / `encodeSampleStream` / `ReadOnceProgram.finalState` witness for
`n = 1`, `m = 1` (`1 * (1 + 1) = 2` input bits). -/
theorem witness_encodeSampleStream_one_bit :
    let P : ReadOnceProgram (1 * (1 + 1)) (Bool × Bool) Bool :=
      { start := (false, false)
        step := fun i s bit =>
          if i.val = 0 then (bit, s.2) else (s.1, if s.1 then bit else false)
        accept := fun s => s.2 }
    let guess : Bool × Bool → BitString 1 := fun s _ => s.2
    encodeSample (n := 1) (fun _ => true) true 0 = true ∧
    encodeSample (n := 1) (fun _ => true) true 1 = true ∧
    guess (P.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x)
      (fun _ => true) (fun _ _ => true))) 0 = true := by
  refine ⟨by decide, by decide, by decide⟩

/-- Domain-guard boundary witness: `IsSecondMomentExtractor`, `IsL2Extractor`, and
`learningSuccProb` require `[Nonempty A]` and `[Nonempty X]`, rejecting empty sample or secret
spaces rather than evaluating `0 / 0 = 0`. -/
example : True := by
  fail_if_success
    have _ : Prop := IsSecondMomentExtractor (fun a (_ : Bool) => Empty.elim a) 36 1000
  fail_if_success
    have _ : Prop := IsL2Extractor (fun a (_ : Bool) => Empty.elim a) 1 1 1
  fail_if_success
    have _ : Prop := IsSecondMomentExtractor (fun (_ : Bool) x => Empty.elim x) 36 1000
  fail_if_success
    have _ : Prop := ∀ (P : ReadOnceProgram 1 Unit (Unit × Bool)) (g : Unit → Empty)
      (M : Unit → Empty → Bool), learningSuccProb P g M = 0
  fail_if_success
    have _ : Prop := ∀ (P : ReadOnceProgram 1 Unit (Empty × Bool)) (g : Unit → Bool)
      (M : Empty → Bool → Bool), learningSuccProb P g M = 0
  trivial

/-- Concrete `n = 0`, `n = 1`, and `n = 20` (`m = 1`, `S = Unit`) instances exercising
`parityLearning_memory_sample_lower_bound` with no `20 ≤ n` guard. -/
theorem witness_parityLearning_small_n :
    let P0 : ReadOnceProgram 1 Unit (BitString 0 × Bool) :=
      { start := ()
        step := fun _ _ _ => ()
        accept := fun _ => false }
    let g0 : Unit → BitString 0 := fun _ i => Fin.elim0 i
    let P1 : ReadOnceProgram 1 Unit (BitString 1 × Bool) :=
      { start := ()
        step := fun _ _ _ => ()
        accept := fun _ => false }
    let g1 : Unit → BitString 1 := fun _ _ => false
    let P20 : ReadOnceProgram 1 Unit (BitString 20 × Bool) :=
      { start := ()
        step := fun _ _ _ => ()
        accept := fun _ => false }
    let g20 : Unit → BitString 20 := fun _ _ => false
    learningSuccProb P0 g0 (fun a x => a ⬝ᵥ x) = 1 ∧
    ((2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 40) < learningSuccProb P0 g0 (fun a x => a ⬝ᵥ x) →
      (2 : ℝ) ^ (((0 : ℕ) : ℝ) ^ 2 / 400) ≤ Fintype.card Unit ∨
        (2 : ℝ) ^ (((0 : ℕ) : ℝ) / 40) ≤ (1 : ℕ)) ∧
    learningSuccProb P1 g1 (fun a x => a ⬝ᵥ x) ≤ (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 40) ∧
    learningSuccProb P20 g20 (fun a x => a ⬝ᵥ x) ≤ (2 : ℝ) ^ (-((20 : ℕ) : ℝ) / 40) := by
  intro P0 g0 P1 g1 P20 g20
  refine ⟨?_, parityLearning_memory_sample_lower_bound P0 g0, ?_, ?_⟩
  · have hnum : #{p : BitString 0 × (Fin 1 → BitString 0) |
        g0 (P0.finalState fun i => (p.2 i, (p.2 i) ⬝ᵥ p.1)) = p.1} = 1 := by decide
    have hden : Fintype.card (BitString 0 × (Fin 1 → BitString 0)) = 1 := by decide
    unfold learningSuccProb
    rw [hnum, hden]
    norm_num
  · by_contra hlt
    push Not at hlt
    exact not_unit_memory_or_one_sample le_rfl
      (parityLearning_memory_sample_lower_bound P1 g1 hlt)
  · by_contra hlt
    push Not at hlt
    exact not_unit_memory_or_one_sample (by norm_num : 1 ≤ 20)
      (parityLearning_memory_sample_lower_bound P20 g20 hlt)

/-- Concrete `n = 1`, `n = 20`, and `n = 100` (`m = 1`, `S = Unit`) bit-by-bit instances exercising
`readOnceProgram_parityLearning_lower_bound` across all three regimes (`n < 20`, `20 ≤ n < 100`,
and `100 ≤ n`). -/
theorem witness_readOnceProgram_parityLearning_all_regimes :
    let P1 : ReadOnceProgram (1 * (1 + 1)) Unit Bool :=
      { start := ()
        step := fun _ _ _ => ()
        accept := fun _ => false }
    let g1 : Unit → BitString 1 := fun _ _ => false
    let P20 : ReadOnceProgram (1 * (20 + 1)) Unit Bool :=
      { start := ()
        step := fun _ _ _ => ()
        accept := fun _ => false }
    let g20 : Unit → BitString 20 := fun _ _ => false
    let P100 : ReadOnceProgram (1 * (100 + 1)) Unit Bool :=
      { start := ()
        step := fun _ _ _ => ()
        accept := fun _ => false }
    let g100 : Unit → BitString 100 := fun _ _ => false
    ((#{p : BitString 1 × (Fin 1 → BitString 1) |
        g1 (P1.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x) p.1 p.2)) = p.1} : ℝ) /
      (Fintype.card (BitString 1 × (Fin 1 → BitString 1)) : ℝ) ≤
        (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 40)) ∧
    ((#{p : BitString 20 × (Fin 1 → BitString 20) |
        g20 (P20.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x) p.1 p.2)) = p.1} : ℝ) /
      (Fintype.card (BitString 20 × (Fin 1 → BitString 20)) : ℝ) ≤
        (2 : ℝ) ^ (-((20 : ℕ) : ℝ) / 40)) ∧
    ((#{p : BitString 100 × (Fin 1 → BitString 100) |
        g100 (P100.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x) p.1 p.2)) = p.1} : ℝ) /
      (Fintype.card (BitString 100 × (Fin 1 → BitString 100)) : ℝ) ≤
        (2 : ℝ) ^ (-((100 : ℕ) : ℝ) / 40)) := by
  intro P1 g1 P20 g20 P100 g100
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact not_unit_memory_or_one_sample le_rfl
      (readOnceProgram_parityLearning_lower_bound P1 g1 hlt)
  · by_contra hlt
    push Not at hlt
    exact not_unit_memory_or_one_sample (by norm_num : 1 ≤ 20)
      (readOnceProgram_parityLearning_lower_bound P20 g20 hlt)
  · by_contra hlt
    push Not at hlt
    exact not_unit_memory_or_one_sample (by norm_num : 1 ≤ 100)
      (readOnceProgram_parityLearning_lower_bound P100 g100 hlt)

/-- Complete evaluation matrix `M (a : X → Bool) (x : X) := a x` is a three-parameter
`L₂`-extractor with `k' = |X| / (2 * 2 ^ (2 * ℓ' + 2 * r')) - 1` via the two-sided Rademacher
sub-Gaussian tail bound `Cslib.BitString.dens_abs_sum_mul_signVal_ge_le`. -/
private theorem isL2Extractor_eval {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (ℓ' r' : ℝ) :
    IsL2Extractor (fun (a : X → Bool) (x : X) => a x)
      ((Fintype.card X : ℝ) / (2 * (2 : ℝ) ^ (2 * ℓ' + 2 * r')) - 1) ℓ' r' := by
  classical
  intro q _ _ hq2
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have htail := Cslib.BitString.dens_abs_sum_mul_signVal_ge_le q
    (V := (2 : ℝ) ^ (2 * ℓ') / Fintype.card X) (t := (2 : ℝ) ^ (-r'))
    (by positivity) hq2 (by positivity)
  have hdens : (Finset.dens
      ({a : X → Bool | (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (a x)|} : Finset _) : ℝ) =
      (#{a : X → Bool | (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (a x)|} : ℝ) /
        Fintype.card (X → Bool) := by
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
  rw [hdens] at htail
  have hexp_eq : -((2 : ℝ) ^ (-r')) ^ 2 / (2 * ((2 : ℝ) ^ (2 * ℓ') / Fintype.card X)) =
      -((Fintype.card X : ℝ) / (2 * (2 : ℝ) ^ (2 * ℓ' + 2 * r'))) := by
    have hε2 : ((2 : ℝ) ^ (-r')) ^ 2 = ((2 : ℝ) ^ (2 * r'))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show -r' * (2 : ℕ) = -(2 * r') by ring, Real.rpow_neg (by norm_num)]
    rw [hε2, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    field_simp [hXpos.ne']
  set E : ℝ := (Fintype.card X : ℝ) / (2 * (2 : ℝ) ^ (2 * ℓ' + 2 * r'))
  have hE0 : 0 ≤ E := by positivity
  have hexp_to_two : Real.exp (-E) ≤ (2 : ℝ) ^ (-E) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_lt_d9])
  have hcomb : 2 * (2 : ℝ) ^ (-E) = (2 : ℝ) ^ (-(E - 1)) := by
    rw [show -(E - 1) = 1 + -E by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [hexp_eq] at htail
  exact htail.trans ((mul_le_mul_of_nonneg_left hexp_to_two zero_le_two).trans hcomb.le)

private theorem card_bitString_real (n : ℕ) :
    (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
  change (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- Concrete non-vacuous asymmetric `k' ≫ ℓ'` / `k' ≫ r'` regime witness for
`learningSuccProb_le_of_isL2Extractor` in the memory-constrained regime `m = log₂ |X|`: on the
evaluation matrix `M (a : BitString 128 → Bool) (x : BitString 128) := a x`
(`k' = 2 ^ 35 - 1`, `ℓ' = 32`, `r' = 14`, `c = 1 / 8`, `γ = 1 / 2`, `r = 7`), every learner of width
`|S| = 2 ^ 131068` reading `m = 128` samples has success probability `≤ 1 / 32`. Here the
query-bit bound `2 ^ m / |X| = 1` and the width bound `|S| / |X|` are both vacuous. -/
private theorem witness_l2Extractor_asymmetric_regime
    (P : ReadOnceProgram 128 (BitString 131068) ((BitString 128 → Bool) × Bool))
    (guess : BitString 131068 → BitString 128) :
    learningSuccProb P guess (fun a x => a x) ≤ 1 / 32 := by
  have hExt_raw := isL2Extractor_eval (X := BitString 128) 32 14
  have hk_eq : (Fintype.card (BitString 128) : ℝ) /
      (2 * (2 : ℝ) ^ (2 * (32 : ℝ) + 2 * (14 : ℝ))) - 1 = 34359738367 := by
    rw [card_bitString_real 128]
    norm_num
  have hExt : IsL2Extractor (fun (a : BitString 128 → Bool) (x : BitString 128) => a x)
      34359738367 32 14 := hk_eq ▸ hExt_raw
  have hS : (Fintype.card (BitString 131068) : ℝ) ≤
      (2 : ℝ) ^ ((1 / 8 : ℝ) * 34359738367 * 32) := by
    rw [card_bitString_real 131068, ← Real.rpow_natCast (2 : ℝ) 131068]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hbd := learningSuccProb_le_of_isL2Extractor hExt (c := 1 / 8) (γ := 1 / 2) (r := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) P guess (by norm_num) hS
  exact hbd.trans (by norm_num)

end CslibFrontierTests.Computability.BranchingProgram.ExtractorLearningLowerBound

end

namespace CslibFrontierTests.Computability.BranchingProgram.ReadOnceExtractorLowerBound

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Probability Cslib.Probability.PMF

private theorem isStrongExtractor_innerProd (N : ℕ) :
    IsStrongExtractor
      (fun (x : BitString N) (s : BitString N) =>
        BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
  have hraw : IsStrongExtractor
      (fun (x : BitString N) (rows : Fin 1 → BitString N) => BitString.LinearHash.hash rows x)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
    refine BitString.LinearHash.isStrongExtractor N 1 (δ := 1 / 2) (by norm_num) ?_
    have hlog : Real.logb 2 (1 / 2 : ℝ)⁻¹ = 1 := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    rw [hlog]
    norm_num
  intro src hsrc
  let eS : (Fin 1 → BitString N) ≃ BitString N := Equiv.funUnique (Fin 1) (BitString N)
  let eO : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  let e : ((Fin 1 → BitString N) × BitString 1) ≃ (BitString N × Bool) :=
    Equiv.prodCongr eS eO
  have hm := dist_map_le
    (src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
      (rows, BitString.LinearHash.hash rows x))
    (PMF.uniformOfFintype ((Fin 1 → BitString N) × BitString 1)) e
  have heq_lhs :
      ((src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
        (rows, BitString.LinearHash.hash rows x)).map e) =
      (src.bind fun x => (PMF.uniformOfFintype (BitString N)).map fun s =>
        (s, BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)) := by
    rw [PMF.map_bind]
    congr 1
    funext x
    rw [PMF.map_comp, ← uniformOfFintype_map_equiv eS, PMF.map_comp]
    refine congrArg (fun f => (PMF.uniformOfFintype (Fin 1 → BitString N)).map f)
      (funext fun rows => ?_)
    simp only [Function.comp_apply, e, eS, eO, Equiv.prodCongr_apply, Equiv.funUnique_apply,
      Prod.map_apply]
    have hrows : (fun _ : Fin 1 => rows default) = rows := funext fun i => by fin_cases i; rfl
    rw [hrows]
    rfl
  rw [heq_lhs, uniformOfFintype_map_equiv] at hm
  exact hm.trans (hraw src hsrc)

/-- Explicit read-once branching program of length `4 + 4` storing `x : BitString 4` in its first
`4` steps and accumulating `∑ j, x j * s j` over `GF(2)` in its final `4` steps. -/
private def innerProdROP4 : ReadOnceProgram (4 + 4) (BitString 4 × Bool) Bool where
  start := (fun _ => false, false)
  step i st b :=
    if h : i.val < 4 then
      (Function.update st.1 ⟨i.val, h⟩ b, st.2)
    else
      (st.1, st.2 ^^ (st.1 ⟨i.val - 4, by omega⟩ && b))
  accept st := st.2

private theorem eval_innerProdROP4 (x s : BitString 4) :
    innerProdROP4.eval (Fin.append x s) = BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0 := by
  revert x s
  decide

/-- Unconditional concrete instantiation of
`rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce` on `innerProdROP4` in the
non-vacuous regime `0 < k = 3 ≤ 4 = N`, `ε = 1 / 4 < 1 / 2` (with zero hypotheses). -/
example : (2 : ℝ) < Fintype.card (BitString 4 × Bool) := by
  have hlb := rpow_lt_card_state_of_isStrongExtractor_sourceFirst_readOnce _
    (isStrongExtractor_innerProd 4) (by norm_num) innerProdROP4 eval_innerProdROP4
  have h2 : (2 : ℝ) ^ (((4 : ℕ) : ℝ) - 3) = 2 := by norm_num
  rwa [h2] at hlb

/-- Unconditional concrete non-vacuous instantiation of
`card_div_rpow_lt_card_of_isStrongExtractor_factorization` on 2-bit output (`Output = BitString 2`,
threshold `1 - 1 / 4 = 3 / 4`) with `N = 5`, `0 < k = 2 ≤ 5`, and `ε = 1 / 2 < 3 / 4` (strictly
above the 1-bit `1 / 2` threshold), with zero hypotheses. -/
example : (8 : ℝ) < Fintype.card (BitString 5) := by
  have hExt : IsStrongExtractor
      (fun (x : BitString 5) (rows : Fin 2 → BitString 5) => BitString.LinearHash.hash rows x)
      (2 : ℝ) ((1 : ℝ) / 2) := by
    refine BitString.LinearHash.isStrongExtractor 5 2 (δ := 1) (by norm_num) ?_
    simp only [inv_one, Real.logb_one, mul_zero, add_zero, Nat.cast_ofNat, le_refl]
  have hε : (1 : ℝ) / 2 < 1 - 1 / (Fintype.card (BitString 2) : ℝ) := by
    rw [BitString.card]
    norm_num
  have hlb := card_div_rpow_lt_card_of_isStrongExtractor_factorization _ hExt hε
    id (fun x rows => BitString.LinearHash.hash rows x) (fun _ _ => rfl)
  have hlhs : (Fintype.card (BitString 5) : ℝ) / (2 : ℝ) ^ (2 : ℝ) = 8 := by
    rw [BitString.card]
    norm_num
  rwa [hlhs] at hlb

/-- Boundary sharpness at `ε = 1 - 1 / |Bool| = 1 / 2`: the constant 1-bit map is a strong
`(2, 1 / 2)`-extractor on `BitString 4` that factors through `Unit` (`|Unit| = 1 ≤ 2 ^ (4 - 2)`),
showing the strict inequality `ε < 1 - 1 / |Output|` cannot be relaxed to `≤`. -/
example :
    IsStrongExtractor (fun (_ : BitString 4) (_ : BitString 1) => false) 2 (1 / 2) ∧
    (Fintype.card Unit : ℝ) ≤ (Fintype.card (BitString 4) : ℝ) / (2 : ℝ) ^ (2 : ℝ) := by
  refine ⟨fun source _ => ?_, ?_⟩
  · rw [PMF.bind_const]
    have hlhs : ((PMF.uniformOfFintype (BitString 1)).map fun s => (s, false)) =
        (PMF.uniformOfFintype (BitString 1)).bind fun s => (PMF.pure false).map (s, ·) := by
      simp only [PMF.map, PMF.pure_bind, Function.comp_def]
    have hconst : dist (PMF.pure false) (PMF.uniformOfFintype Bool) = 1 / 2 := by
      rw [dist_pure_left, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    rw [hlhs, ← uniformOfFintype_prod, dist_bind_pair]
    simp only [hconst, ← Finset.sum_mul, sum_toReal, one_mul, le_refl]
  · rw [Fintype.card_unit, BitString.card]
    norm_num

/-- Domain-guard boundary witness: `card_div_rpow_lt_card_of_isStrongExtractor_factorization`
requires `[Nonempty Input]`, excluding `Input = Empty` where `IsStrongExtractor` is vacuous and
`0 / 2 ^ k < 0` is false for `S = Empty`. -/
example : True := by
  fail_if_success
    have _ := card_div_rpow_lt_card_of_isStrongExtractor_factorization
      (Input := Empty) (Seed := Bool) (Output := Bool) (S := Empty)
      (fun x _ => Empty.elim x) (k := 1) (ε := 0)
  trivial

end CslibFrontierTests.Computability.BranchingProgram.ReadOnceExtractorLowerBound
