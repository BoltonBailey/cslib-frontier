/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CompositeResiduosity
import CslibFrontier.Crypto.Computational.ModulusGeneration
import CslibFrontier.Crypto.Computational.RabinFactoring.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime
meta import CslibFrontier.Crypto.Computational.RabinFactoring

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for Rabin Factoring, Residuosity, and Miller–Rabin

Consolidates concrete evaluation and sharpness witnesses for `RabinFactoring`,
`CompositeResiduosity`, `QuadraticResiduosity`, `MillerRabin`, and `ModulusGeneration`:
1. Rabin squaring, CRT square roots (including 31-bit Blum prime regression guards),
   `qrEulerTest`, `dcrTotientTest`, and Jacobi symbols mod `15`.
2. Miller–Rabin deterministic `0` / `1` rejection, `t = 0` acceptance, exact `n = 9` (`4⁻¹` and
   `(4 ^ 2)⁻¹`), and `n = 15` strong-liar lower/upper bounds (`(2 / 15) ^ 2` vs `100⁻¹`), plus
   `randomPrime 0` and `genModulus 16` failure-bound check.
3. Finite-control reductions, recovery, `(21 : ℝ≥0)⁻¹` trivial floor, weak-modulus refutations
   on `21 = 3 * 7`, and `N = 65` non-Blum `crtSqrt` sharpness.
-/

namespace CslibFrontierTests.Crypto.RabinFactoring

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### 1. Rabin squaring, residuosity tests, and Jacobi symbols -/

example :
    rabinEval 21 2 = 4 ∧
    rabinEval 21 5 = 4 ∧
    rabinFactorPair (2 + 5) 21 = (7, 3) ∧
    crtSqrt (rabinEval 21 5) 3 7 ^ 2 % 21 = rabinEval 21 5 ∧
    -- Outside `BlumDesc` (`5 ≡ 13 ≡ 1 [MOD 4]`), `crtSqrt`'s `(p + 1) / 4` formula fails on `65`.
    (crtSqrt (rabinEval (5 * 13) 2) 5 13) ^ 2 % (5 * 13) ≠ rabinEval (5 * 13) 2 ∧
    qrEulerTest 21 4 3 7 = true ∧
    qrEulerTest 21 20 3 7 = false ∧
    dcrTotientTest 15 (2 ^ 15 % 225) 3 5 = true ∧
    dcrTotientTest 15 16 3 5 = false := by
  decide

-- 31-bit Blum prime regression guards (`a = 2147483647`, `b = 2147483587`, both `≡ 3 [MOD 4]`):
-- exercises all three `Nat.powMod` steps in `crtSqrt` with exponents exceeding `5 * 10^8`.
set_option linter.hashCommand false in
#guard
  let a := 2147483647
  let b := 2147483587
  let n := a * b
  let y := rabinEval n 123456789
  crtSqrt 9 a b == 4611685885283401786 &&
    rabinEval n (crtSqrt 9 a b) == 9 &&
    rabinEval n (crtSqrt y a b) == y

example :
    letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    (ZMod.unitOfCoprime 4 (by decide) : (ZMod 15)ˣ) ∈ Subgroup.square (ZMod 15)ˣ ∧
    jacobiSymbol 3 5 (ZMod.unitOfCoprime 4 (by decide)) = 1 ∧
    jacobiSymbol 3 5 (ZMod.unitOfCoprime 2 (by decide)) = 1 ∧
    jacobiSym 2 15 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact ⟨Subgroup.mem_square.mpr ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩,
    by decide, by decide,
    (jacobiSymbol_eq_jacobiSym 3 5 (ZMod.unitOfCoprime 2 (by decide))).symm.trans (by decide)⟩

/-! ### 2. Miller–Rabin sharpness boundaries and random modulus generation -/

example :
    ProbComp.eval (randomPrime 0) = PMF.pure none ∧
    ProbComp.eval (millerRabinRound 0) true = 0 ∧
    ProbComp.eval (millerRabinTest 1 2) true = 0 ∧
    ProbComp.eval (millerRabinTest 9 0) true = 1 ∧
    ProbComp.eval (millerRabinRound 9) true = 4⁻¹ ∧
    ProbComp.eval (millerRabinTest 9 2) true = (4 ^ 2)⁻¹ ∧
    ¬ ProbComp.eval (millerRabinTest 9 2) true ≤ (32 : ℝ≥0∞)⁻¹ := by
  have h0 : ProbComp.eval (millerRabinRound 0) true = 0 := by
    rw [eval_millerRabinRound]
    simp [Complexity.MillerRabin.verifier]
  have h1 : ProbComp.eval (millerRabinRound 1) true = 0 := by
    rw [eval_millerRabinRound]
    simp [Complexity.MillerRabin.verifier]
  refine ⟨by simp [randomPrime], h0, ?_, ?_, eval_millerRabinRound_nine,
    eval_millerRabinTest_nine 2, fun hle => ?_⟩
  · rw [eval_millerRabinTest_true, h1]
    norm_num
  · simpa only [pow_zero, inv_one] using eval_millerRabinTest_nine 0
  · rw [eval_millerRabinTest_nine 2] at hle
    norm_num at hle

example :
    ((2 : ℝ≥0∞) / 15) ^ 2 ≤ ProbComp.eval (millerRabinTest 15 2) true ∧
    ProbComp.eval (millerRabinTest 15 2) true ≤ (4 ^ 2)⁻¹ ∧
    ¬ ProbComp.eval (millerRabinTest 15 2) true ≤ (100 : ℝ≥0∞)⁻¹ ∧
    (ProbComp.eval (genModulus 16)).toOuterMeasure {out | ¬ ∃ p q,
      out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧ 2 ^ (16 - 1) ≤ p ∧ p < 2 ^ 16 ∧
        2 ^ (16 - 1) ≤ q ∧ q < 2 ^ 16} ≤ 1538 * (2 ^ 16)⁻¹ := by
  have hlo : ((2 : ℝ≥0∞) / 15) ^ 2 ≤ ProbComp.eval (millerRabinTest 15 2) true :=
    eval_millerRabinTest_ge_two_div_pow (by decide) (by norm_num) 2
  have hhi : ProbComp.eval (millerRabinTest 15 2) true ≤ (4 ^ 2)⁻¹ :=
    eval_millerRabinTest_le_quarter_pow_of_not_prime (by norm_num) 2
  refine ⟨hlo, hhi, fun hle => ?_,
    (toOuterMeasure_genModulus_invalid_le_inv_two_pow 16).trans_eq (by norm_num)⟩
  have h15 : (15⁻¹ : ℝ≥0∞) * 15 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h100 : (100⁻¹ : ℝ≥0∞) * 100 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hbad : (2 : ℝ≥0∞) ^ 2 * 100 ≤ 15 ^ 2 := by
    calc (2 : ℝ≥0∞) ^ 2 * 100
        = ((2 : ℝ≥0∞) * 15⁻¹ * 15) ^ 2 * 100 := by rw [mul_assoc, h15, mul_one]
      _ = ((2 : ℝ≥0∞) / 15) ^ 2 * 15 ^ 2 * 100 := by rw [← div_eq_mul_inv, mul_pow]
      _ ≤ 100⁻¹ * 15 ^ 2 * 100 := by gcongr; exact hlo.trans hle
      _ = 15 ^ 2 := by rw [mul_right_comm, h100, one_mul]
  norm_num at hbad

/-! ### 3. Finite-control reductions, weak-modulus breaks, and non-Blum sharpness -/

example :
    let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
    let blum21Gen : BlumGen := fun _ => PMF.pure blum21
    let mod21Setup : ℕ → PMF ModulusDesc := fun _ => PMF.pure blum21.toModulusDesc
    let ε₁ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
      fun _ B => 1 + (B.tapes + B.states : ℕ)
    (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin (factoringGame blum21Gen) WithinModulusFactoringControl
        fun n B => ε₁ n (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
          (Probability.ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B))) ∧
    (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl
        fun n B => 3 * ε₁ n (Probability.ControlTime.samplePrepareControlProfile k₁ s₁ c₁ d₁
          (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
            (Probability.ControlTime.prepareControlProfile k₃ s₃ c₃ d₃ B)))) ∧
    (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin (modulusFactoringGame fun k => (mod21Setup k).map ModulusDesc.modulus)
        WithinModulusFactoringControl
        fun n B => ε₁ n (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
          (Probability.ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B))) ∧
    (∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧ 1 ≤ c₄ ∧ 1 ≤ d₄ ∧ 1 ≤ c₅ ∧ 1 ≤ d₅ ∧
      Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl
        fun n B => 3 * ε₁ n (Probability.ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
          (Probability.ControlTime.prepareControlProfile k₁ s₁ c₁ d₁
            (Probability.ControlTime.samplePrepareControlProfile k₃ s₃ c₃ d₃
              (Probability.ControlTime.wrapControlProfile k₄ s₄ c₄ d₄
                (Probability.ControlTime.prepareControlProfile k₅ s₅ c₅ d₅ B)))))) := by
  let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
  let blum21Gen : BlumGen := fun _ => PMF.pure blum21
  let mod21Setup : ℕ → PMF ModulusDesc := fun _ => PMF.pure blum21.toModulusDesc
  let ε₁ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0 :=
    fun _ B => 1 + (B.tapes + B.states : ℕ)
  have hmod : ∀ n, (mod21Setup n).map ModulusDesc.modulus = (blum21Gen n).map BlumDesc.modulus :=
    fun _ => by simp [mod21Setup, blum21Gen, BlumDesc.toModulusDesc_modulus]
  have hRab1 : Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε₁ :=
    fun n B A _ => (Game.succProbability_le_one _).trans (by simp [ε₁])
  have hFac1 : Game.SuccWithin (factoringGame blum21Gen) WithinModulusFactoringControl ε₁ :=
    fun n B F _ => (Game.succProbability_le_one _).trans (by simp [ε₁])
  have hQR1 : Game.IndistinguishableWithin (qrRealGame mod21Setup) (qrIdealGame mod21Setup)
      WithinQRControl ε₁ := fun n B D _ => by
    rw [Game.advantage]
    refine le_trans (NNReal.coe_le_coe.mp (abs_sub_le_iff.mpr ⟨?_, ?_⟩)) (le_self_add)
    · exact (sub_le_self _ (NNReal.coe_nonneg _)).trans
        (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
    · exact (sub_le_self _ (NNReal.coe_nonneg _)).trans
        (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hfr⟩ :=
    factoring_succWithin_of_rabinControlWithin
  obtain ⟨k₃, s₃, c₃, d₃, k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅, hc₃, hd₃, hc₄, hd₄, hc₅, hd₅, hrf⟩ :=
    rabinInversion_succWithin_of_factoringControlWithin
  obtain ⟨k₆, s₆, c₆, d₆, k₇, s₇, c₇, d₇, hc₆, hd₆, hc₇, hd₇, hmq⟩ :=
    modulusFactoring_succWithin_of_qrControlWithin
  obtain ⟨a₁, b₁, e₁, f₁, a₂, b₂, e₂, f₂, a₃, b₃, e₃, f₃, a₄, b₄, e₄, f₄, a₅, b₅, e₅, f₅,
    ha₁, hb₁, ha₂, hb₂, ha₃, hb₃, ha₄, hb₄, ha₅, hb₅, hrq⟩ :=
    rabinInversion_succWithin_of_qrControlWithin
  exact ⟨⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hfr blum21Gen hRab1⟩,
    ⟨k₃, s₃, c₃, d₃, k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅, hc₃, hd₃, hc₄, hd₄, hc₅, hd₅,
      hrf blum21Gen hFac1⟩,
    ⟨k₆, s₆, c₆, d₆, k₇, s₇, c₇, d₇, hc₆, hd₆, hc₇, hd₇, hmq mod21Setup hQR1⟩,
    ⟨a₁, b₁, e₁, f₁, a₂, b₂, e₂, f₂, a₃, b₃, e₃, f₃, a₄, b₄, e₄, f₄, a₅, b₅, e₅, f₅,
      ha₁, hb₁, ha₂, hb₂, ha₃, hb₃, ha₄, hb₄, ha₅, hb₅, hrq blum21Gen hmod hQR1⟩⟩

example :
    let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
    let blum21Gen : BlumGen := fun _ => PMF.pure blum21
    ((21 : NNReal)⁻¹ ≤
      Game.succProbability (rabinInversionGame blum21Gen rabinTrivialOneInverter 0)) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B rabinTrivialOneInverter) ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal},
        ε 0 B < (21 : NNReal)⁻¹ →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) ∧
    (¬ RabinOneWay blum21Gen) := by
  let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
  let blum21Gen : BlumGen := fun _ => PMF.pure blum21
  have hle : ∀ n, ∀ desc ∈ (blum21Gen n).support, desc.modulus ≤ 21 := by
    intro n desc hdesc
    rw [PMF.mem_support_pure_iff] at hdesc
    subst hdesc
    decide
  have hnonneg : ¬ Negligible fun _ : ℕ => (21 : NNReal)⁻¹ :=
    not_negligible_const (by norm_num)
  obtain ⟨B, hB, hw, href⟩ := not_rabinInversion_succWithin_of_modulus_le
  exact ⟨succProbability_rabinInversionGame_trivialOne_ge blum21Gen 0 21 (hle 0),
    ⟨B, hB, hw, fun {ε} hε => href blum21Gen 0 21 (hle 0) hε⟩,
    not_rabinOneWay_of_nonnegl_modulus_inv (M := fun _ => 21)
      (Filter.Eventually.of_forall hle) hnonneg⟩

example :
    let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
    let blum21Gen : BlumGen := fun _ => PMF.pure blum21
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B
        (factorToRabin (knownCompanionGcdAdversary fun _ => 33))) ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal}, ε 0 B < 1 →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B (factorToRabin fermatFactorAdversary)) ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal}, ε 0 B < 1 →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) ∧
    (∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B
        (factorToRabin (fermatFactorLinearAdversary 2 1))) ∧
      ∀ {ε : ℕ → Probability.ControlTime.ControlProfile → NNReal}, ε 0 B < 1 →
        ¬ Game.SuccWithin (rabinInversionGame blum21Gen) WithinRabinInversionControl ε) := by
  let blum21 : BlumDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
  let blum21Gen : BlumGen := fun _ => PMF.pure blum21
  have hmass : (((blum21Gen 0).map BlumDesc.modulus).toOuterMeasure ({21} : Set ℕ)).toNNReal =
      1 := by
    simp [blum21Gen, blum21, BlumDesc.modulus]
  have hM : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 33)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
    fun_prop
  obtain ⟨B₁, hB₁, hw₁, href₁⟩ := not_rabinControlWithin_of_sharedFactor hM
  obtain ⟨B₂, hB₂, hw₂, href₂⟩ := not_rabinControlWithin_of_closeFactors
  obtain ⟨B₃, hB₃, hw₃, href₃⟩ := not_rabinControlWithin_of_linearCloseFactors 2 1
  have hshare : ∀ N ∈ ({21} : Set ℕ), SharesFactorWith 33 N := by
    intro N hN
    rcases hN with rfl
    exact ⟨3, 7, 11, by decide, by decide, by decide, by decide, by decide⟩
  have hclose : ∀ N ∈ ({21} : Set ℕ), HasCloseFactors N := by
    intro N hN
    rcases hN with rfl
    refine ⟨3, 7, by decide, by decide, ⟨5, by decide⟩, ?_, by decide⟩
    rw [abs_sub_lt_two_mul_rpow_iff (by norm_num)]
    norm_num
  have hlin : ∀ N ∈ ({21} : Set ℕ), HasLinearCloseFactors 2 1 N := by
    intro N hN
    rcases hN with rfl
    refine ⟨3, 7, by decide, by decide, by decide, by decide, ?_, by decide⟩
    norm_num
    simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 168) (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨⟨B₁, hB₁, hw₁, fun {ε} hε => href₁ blum21Gen 0 ({21} : Set ℕ) hshare (hmass ▸ hε)⟩,
    ⟨B₂, hB₂, hw₂, fun {ε} hε => href₂ blum21Gen 0 ({21} : Set ℕ) hclose (hmass ▸ hε)⟩,
    ⟨B₃, hB₃, hw₃, fun {ε} hε => href₃ blum21Gen 0 ({21} : Set ℕ) hlin (hmass ▸ hε)⟩⟩

end CslibFrontierTests.Crypto.RabinFactoring
