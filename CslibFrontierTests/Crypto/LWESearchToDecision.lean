/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

import CslibFrontier.Crypto.Computational.LWE.Basic
import CslibFrontier.Crypto.Computational.LWE.Module
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Concrete
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRDPolyTime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# LWE Decision, Module-LWE, Search-to-Decision, and FRD Trapdoor Tests

Consolidated concrete, encoding (`encInput`, `ModuleLWE.encInput`), non-vacuity,
search-to-decision, and full-rank-difference trapdoor tests for LWE.
-/

section

namespace CslibFrontierTests.DecisionLWE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.LWE Turing.MultiTapeTM
open scoped Matrix

private def toyA : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2)) := !![3; 1]
private def toyS : Fin 1 → ZMod (2 ^ 2) := ![2]
private def toyE : Fin 2 → ZMod (2 ^ 2) := ![1, 3]

-- `[b | A]` puts the target first in each row.
example : augmentedMatrix toyA ![0, 2] = !![0, 3; 2, 1] := by decide

-- The real experiment's sample `(A, A s + e)` is the key generator's public matrix
-- `[A t + e | A]`: here `3 * 2 + 1 = 3` and `1 * 2 + 3 = 1` modulo 4.
example : publicMatrix toyA toyS toyE = augmentedMatrix toyA (toyA *ᵥ toyS + toyE) := rfl
example : publicMatrix toyA toyS toyE = !![3, 3; 1, 1] := by decide

-- Encoded words are unchanged: a distinguisher machine reads the framed unary security parameter
-- followed by the binary word of `[b | A]`, which is what `realEnsemble` samples.
example (n m w : ℕ → ℕ) (x : Input n m w) :
    encInput n m w x = encProd encUnary encBits
      (x.secParam, Matrix.toBinary (augmentedMatrix x.matrix x.target)) := rfl

end CslibFrontierTests.DecisionLWE

end

section

namespace CslibFrontierTests.DecisionModuleLWE

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped Matrix

-- Over `ℤ_5[X] / (X^2 + 1)`: `X · (1 + X) + 1 = 1 + X + X^2 = X`, since `X^2 = -1`.
example : ModuleLWE.sample (!![![0, 1]] : Matrix (Fin 1) (Fin 1) (Fin 2 → ZMod 5)) ![![1, 1]]
    ![![1, 0]] = ![![0, 1]] := by
  decide

-- Encoded words are unchanged: a distinguisher machine reads the framed unary security parameter
-- followed by the encoded pair `(A, b)`, which is what `realEnsemble` samples.
example (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (x : ModuleLWE.Input m d n q) :
    ModuleLWE.encInput m d n q x =
      encProd encUnary encBits (x.secParam, ModuleLWE.encodeSample (x.matrix, x.target)) := rfl

/-- With uniform errors the real game is the random game, for every secret law: `A · s + e` is
uniform and independent of `(A, s)`. -/
theorem realGame_uniform_error_eq_randomGame {m d n q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.realGame secretLaw (PMF.uniformOfFintype _) D = ModuleLWE.randomGame D := by
  simp only [ModuleLWE.realGame, ModuleLWE.randomGame, ModuleLWE.eval_realExperiment,
    ModuleLWE.eval_randomExperiment, PMF.monad_bind_eq_bind]
  refine Eq.trans ?_ (PMF.bind_const secretLaw _)
  congr 1 with s : 1
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin m → Fin n → ZMod q))]
  congr 1 with A : 1
  exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (moduleSISMap A s))
    fun b => ProbComp.eval (D A b)

/-- **`DecisionModuleLWEWith` is satisfiable**: with uniform errors every distinguisher has
advantage `0`, whatever the secret law and parameters. -/
theorem decisionModuleLWEWith_uniform_error (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))) :
    DecisionModuleLWEWith m d n q secret
      fun κ => PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ)) := by
  intro D _
  simp only [realGame_uniform_error_eq_randomGame, Game.advantage_self]
  exact negligible_zero

end CslibFrontierTests.DecisionModuleLWE

end

section

namespace CslibFrontierTests.Crypto.LWESearchToDecision

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeLWE
open Turing.MultiTapeTM
open scoped NNReal

/-- Two estimators per coordinate plus the uniform one, two trials each, one row per block. -/
example : searchSamples 1 2 2 1 = 6 := rfl

example : trueCount ![true, false, true] = 2 := by decide

/-- Re-randomizing `[b | a] = [1 | 2]` over `ZMod 3` by `s' = 1` gives `[1 + 2 | 2] = [0 | 2]`. -/
example :
    rerandomizeSecret (n := 1) (m := 1) (q := 3) (fun _ => ![1, 2]) (fun _ => 1) =
      fun _ => ![0, 2] := by
  funext i c
  fin_cases i
  fin_cases c <;> decide

/-- A positive-gap LWE distinguisher testing whether the target entry `b` is `0`
(`bits = encMatrix 1 2 2 ![![0, 0]]` or `bits = encMatrix 1 2 2 ![![0, 1]]`). -/
def posGapDistinguisher (bits : List Bool) : ProbComp Bool :=
  pure (decide
    (bits = encMatrix 1 2 2 (Matrix.of ![![0, 0]]) ∨
      bits = encMatrix 1 2 2 (Matrix.of ![![0, 1]])))

private def vec1Equiv : ZMod 2 ≃ (Fin 1 → ZMod 2) where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i => by fin_cases i; rfl

private def mat11Equiv : ZMod 2 ≃ Matrix (Fin 1) (Fin 1) (ZMod 2) where
  toFun a := Matrix.of fun _ _ => a
  invFun A := A 0 0
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i; fin_cases j; rfl

private theorem mat11Equiv_apply (a : ZMod 2) (i j : Fin 1) : mat11Equiv a i j = a := rfl

private def mat12Equiv : ZMod 2 × ZMod 2 ≃ Matrix (Fin 1) (Fin 2) (ZMod 2) where
  toFun p := Matrix.of fun _ => ![p.1, p.2]
  invFun M := (M 0 0, M 0 1)
  left_inv p := by cases p; rfl
  right_inv M := by ext i j; fin_cases i; fin_cases j <;> rfl

private theorem pi_fin1_pure_zero :
    PMF.pi (fun _ : Fin 1 => PMF.pure (0 : ZMod 2)) = PMF.pure (fun _ => 0) := by
  ext e
  have he : (e = fun _ => 0) ↔ e 0 = 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  simp [PMF.pi_apply, PMF.pure_apply, he]

private theorem posGapDistinguisher_encMatrix (M : Matrix (Fin 1) (Fin 2) (ZMod 2)) :
    posGapDistinguisher (encMatrix 1 2 2 M) = pure (decide (M 0 0 = 0)) := by
  have hiff : (M = Matrix.of ![![0, 0]] ∨ M = Matrix.of ![![0, 1]]) ↔ M 0 0 = 0 := by
    revert M; decide
  simp only [posGapDistinguisher, EmbeddingLike.apply_eq_iff_eq]
  exact congrArg pure (decide_eq_decide.mpr hiff)

/-- Under `n = m = 1, q = 2` and zero noise, `posGapDistinguisher` accepts real samples with
probability `3 / 4` (since `a * s = 0` for `3` of the `4` uniform pairs `(s, a)`). -/
theorem posGapDistinguisher_real_accept :
    (Game.succProbability (distinguishingGame
      (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
      posGapDistinguisher) : ℝ) = 3 / 4 := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, realEnsemble, PMF.monad_bind_eq_bind,
    PMF.bind_map]
  change (((LWE.publicMatrixLaw 1 1 (pure (0 : ZMod 2))).bind fun M =>
    ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = 3 / 4
  simp only [posGapDistinguisher_encMatrix, ProbComp.eval_pure, LWE.publicMatrixLaw,
    pi_fin1_pure_zero, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind]
  rw [← PMF.uniformOfFintype_map_equiv vec1Equiv, ← PMF.uniformOfFintype_map_equiv mat11Equiv]
  simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
    PMF.pure_apply, LWE.publicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.cons_zero,
    vec1Equiv, mat11Equiv_apply, Equiv.coe_fn_mk, add_zero, tsum_fintype, ZMod.card]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), mul_zero, zero_mul, mul_one,
    decide_true, (by decide : decide ((1 : ZMod 2) = 0) = false), Bool.true_eq_false, ↓reduceIte,
    add_zero, Nat.cast_ofNat, ENNReal.inv_two_add_inv_two]
  rw [ENNReal.toReal_add (by norm_num) (ENNReal.mul_ne_top (by norm_num) (by norm_num)),
    ENNReal.toReal_mul]
  norm_num

/-- Under `n = m = 1, q = 2`, `posGapDistinguisher` accepts uniform samples with probability
`1 / 2`. -/
theorem posGapDistinguisher_uniform_accept :
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
      posGapDistinguisher) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind,
    PMF.bind_map]
  change (((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 2))).bind fun M =>
    ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = 1 / 2
  simp only [posGapDistinguisher_encMatrix, ProbComp.eval_pure]
  rw [← PMF.uniformOfFintype_map_equiv mat12Equiv, ← PMF.uniformOfFintype_prod]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.bind_apply,
    PMF.uniformOfFintype_apply, PMF.pure_apply, mat12Equiv, Equiv.coe_fn_mk, Matrix.of_apply,
    Matrix.cons_val_zero, tsum_fintype, ZMod.card]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul]

/-- `posGapDistinguisher` achieves Decision LWE advantage `|3 / 4 - 1 / 2| = 1 / 4`. -/
theorem posGapDistinguisher_advantage :
    (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) = 1 / 4 := by
  rw [Game.coe_advantage, posGapDistinguisher_real_accept, posGapDistinguisher_uniform_accept]
  norm_num

/- ### Tests for `SearchToDecision.Efficient` -/

example : argmaxGuess 3 5 [2, 5, 1] = 2 := by decide

example : argmaxGuess 2 0 [0, 4] = 1 := by decide

example : unflattenRows 2 2 [1, 2, 3, 4] = [[1, 2], [3, 4]] := by decide

example : shiftRerandomizeRows 1 1 3 0 0 [[1, 2]] [0] [1] = [[1, 0]] := by decide

/-- Concrete TV + Hoeffding bound specialized to `posGapDistinguisher`. -/
theorem searchToDecisionWord_posGapDistinguisher (N width : ℕ) :
    1 - (1 * 2 + 1) * (2 * Real.exp (-(N * (1 / 4 : ℝ) ^ 2) / 8)) -
        ((N * (1 * (1 + 1) + 1 * 2 * (1 + 1)) : ℕ) : ℝ) * ((2 : ℝ) / 2 ^ width) ≤
      Game.succProbability (searchGame 1 (searchSamples 1 2 N 1) 2 (pure 0)
        (reduceSearchToDecisionWord 0 1 1 2 N width (fun _ => posGapDistinguisher))) := by
  have h := searchToDecisionWord (n := 1) (m := 1) (q := 2) (noise := pure 0)
    0 (fun _ => posGapDistinguisher) N width
  rwa [posGapDistinguisher_advantage] at h

/-- Nonvacuity witness for `PrimeDecisionLWE`: for fixed dimension `n = 1`, sample count `m = 1`,
modulus `q = 2`, and zero noise, `posGapDistinguisher` achieves constant advantage `1 / 4`. -/
theorem not_primeDecisionLWE_const :
    ¬ PrimeDecisionLWE (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) := by
  intro hdec
  have hD : IsPPT encBool (fun _ => posGapDistinguisher) :=
    (ComputableInPolyTime.decide_or
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 0]]))))
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 1]]))))).isPPTOn
  have hneg := hdec (fun _ => posGapDistinguisher) hD
  have hadv (κ : ℕ) :
      Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) κ)
          posGapDistinguisher)
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
          posGapDistinguisher) = (4⁻¹ : ℝ≥0) := by
    apply NNReal.coe_injective
    change (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) = ((4⁻¹ : ℝ≥0) : ℝ)
    rw [posGapDistinguisher_advantage]
    norm_num
  have heq : (fun κ => Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) κ)
          posGapDistinguisher)
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
          posGapDistinguisher)) = fun _ => (4⁻¹ : ℝ≥0) := funext hadv
  rw [heq] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- Nonvacuity witness for `PrimeSearchLWE`: for fixed dimension `n = 1` and modulus `q = 2`,
guessing the constant zero secret vector succeeds with probability `1 / 2`. -/
theorem not_primeSearchLWE_const :
    ¬ PrimeSearchLWE (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) := by
  intro hsearch
  let solver : ℕ → List Bool → ProbComp (List Bool) :=
    fun _ _ => pure (encZModVec 1 2 (fun _ => 0))
  have hsolver : IsPPT encBits solver :=
    (ComputableInPolyTime.const (encIn := encProd encUnary encBits)
      (encOut := encBits) (encZModVec 1 2 (fun _ => 0))).isPPTOn
  have hneg := hsearch solver hsolver
  have hsucc (κ : ℕ) :
      Game.succProbability (searchGame 1 1 2 (PMF.pure 0) (solver κ)) = (2⁻¹ : ℝ≥0) := by
    change ((searchGame 1 1 2 (PMF.pure 0) (solver κ)) true).toNNReal = (2⁻¹ : ℝ≥0)
    simp only [searchGame, solver, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const]
    rw [← PMF.uniformOfFintype_map_equiv vec1Equiv]
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
      PMF.pure_apply, tsum_fintype, ZMod.card]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h0 : vec1Equiv 0 = (fun _ : Fin 1 => (0 : ZMod 2)) := rfl
    have h1 : encZModVec 1 2 (vec1Equiv 1) ≠ encZModVec 1 2 (fun _ => 0) :=
      (encZModVec 1 2).injective.ne fun h => by
        have := congrFun h 0
        contradiction
    simp only [h0, ite_mul, one_mul, zero_mul, tsum_ite_eq, decide_true, h1.symm, decide_false,
      Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [ENNReal.toNNReal_inv, Nat.cast_ofNat, ENNReal.toNNReal_ofNat]
  have heq : (fun κ => Game.succProbability (searchGame 1 1 2 (PMF.pure 0) (solver κ))) =
      fun _ => (2⁻¹ : ℝ≥0) := funext hsucc
  rw [heq] at hneg
  exact not_negligible_const (by norm_num) hneg

/-! ### Tests for `SearchToDecision.Concrete` -/

section ConcreteTests

open Probability.ControlTime Turing.MultiTapeTM

-- Concrete TV-error `< 1` operating regime at the realizable `1 / 2` blind-guess floor (`n = 1`,
-- `q = 2`), verifying both `1 / 2 + TV < 1` and non-trivial `sqrt(log)` advantage `< 1`.
example (noise : PMF (ZMod 2)) (adversary : ℕ → List Bool → ProbComp Bool)
    (hs : (Game.succProbability (searchGame 1 (searchSamples 1 2 100 2) 2 noise
      (reduceSearchToDecisionWord 0 1 2 2 100 20 adversary)) : ℝ) ≤ 1 / 2) :
    (1 / 2 : ℝ) + searchToDecisionTVError 1 2 2 100 20 < 1 ∧
      (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => noise) 0)
          (adversary 0))
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
          (adversary 0)) : ℝ) < 1 := by
  have hlt : (1 / 2 : ℝ) + searchToDecisionTVError 1 2 2 100 20 < 1 := by
    dsimp only [searchToDecisionTVError]
    norm_num
  have hsqrt := advantage_le_sqrt_log_of_search_succ_le 0 adversary 100 20 (by omega) hs hlt
  have hrhs : Real.sqrt (8 / (100 : ℝ) *
      Real.log (2 * ((1 * 2 + 1 : ℕ) : ℝ) /
        (1 - 1 / 2 - searchToDecisionTVError 1 2 2 100 20))) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have harg_lt : 2 * ((1 * 2 + 1 : ℕ) : ℝ) /
        (1 - 1 / 2 - searchToDecisionTVError 1 2 2 100 20) < Real.exp 3 := by
      have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at hsum
        norm_num at hsum
        exact hsum
      have hpow : (8 / 3 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hexp1 3
      rw [← Real.exp_natCast_mul] at hpow
      have hexp : (18 : ℝ) < Real.exp 3 := by norm_num at hpow; linarith
      dsimp only [searchToDecisionTVError]
      have hval : 2 * ((1 * 2 + 1 : ℕ) : ℝ) /
          (1 - 1 / 2 - ((100 * (2 * (1 + 1) + 1 * 2 * (1 + 2)) : ℕ) : ℝ) *
            ((2 : ℝ) / 2 ^ 20)) < 18 := by
        norm_num
      linarith
    have harg_pos : 0 < 2 * ((1 * 2 + 1 : ℕ) : ℝ) /
        (1 - 1 / 2 - searchToDecisionTVError 1 2 2 100 20) := by
      dsimp only [searchToDecisionTVError]
      norm_num
    have hlog := (Real.log_lt_iff_lt_exp harg_pos).mpr harg_lt
    linarith
  exact ⟨hlt, hsqrt.trans_lt hrhs⟩

-- Amplified `43 / 80` bound exercised on `posGapDistinguisher` (`adv = 1 / 4`, `C = 4`).
example :
    (43 / 80 : ℝ) ≤ Game.succProbability (searchGame 1
      (searchSamples 1 2 (searchAmpTrials 1 2 0 4) 1) 2 (PMF.pure 0)
      (reduceSearchToDecisionWord 0 1 1 2 (searchAmpTrials 1 2 0 4)
        (searchAmpWidth 1 1 2 0 (searchAmpTrials 1 2 0 4)) (fun _ => posGapDistinguisher))) := by
  have hadv : (4 : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) := by
    rw [posGapDistinguisher_advantage]
    norm_num
  exact fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord (κ := 0) (C := 4)
    (PMF.pure 0) (fun _ => posGapDistinguisher) (by omega) hadv

-- Concrete, hypothesis-free `m = 0` recovery (`n = id`, `q = 2`) and `ControlProfile` extractions
-- on `posGapDistinguisher` (`n = 2, m = 0, q = 2`).
example :
    PrimeSearchLWE id (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0) ∧
    (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => 2) (fun _ => 0) (fun _ => 2)
        (fun _ => PMF.pure 0) 0) posGapDistinguisher)
      (distinguishingGame (uniformEnsemble (fun _ => 2) (fun _ => 0) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) < (4 : ℝ)⁻¹ := by
  have hm0 : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encUnary := ComputableInPolyTime.const 0
  have hn2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hq2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := ComputableInPolyTime.const 2
  have hN100 : ComputableInPolyTime (fun _ : ℕ => 100) encUnary encUnary :=
    ComputableInPolyTime.const 100
  have hw20 : ComputableInPolyTime (fun _ : ℕ => 20) encUnary encUnary :=
    ComputableInPolyTime.const 20
  have hC4 : ComputableInPolyTime (fun _ : ℕ => 4) encUnary encUnary := ComputableInPolyTime.const 4
  have hD : IsPPT encBool (fun _ => posGapDistinguisher) :=
    (ComputableInPolyTime.decide_or
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 0]]))))
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 1]]))))).isPPTOn
  have hconc0 : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame κ 0 2 (PMF.pure 0) (A κ))
      WithinPrimeSearchControl (fun κ _ => (1 / 2 : ℝ≥0) ^ κ) := by
    intro κ _ solver _
    have hle := succProbability_searchGame_m_zero_le κ 2 (PMF.pure 0) (solver κ)
    simpa only [Nat.cast_ofNat, inv_pow, one_div] using hle
  have hsearch_rec :
      PrimeSearchLWE id (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0) :=
    primeSearchLWE_of_controlWithin id (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0)
      hconc0 (fun _ _ => negligible_geometric (by norm_num))
  have hconc2 : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame 2 0 2 (PMF.pure 0) (A κ))
      WithinPrimeSearchControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
    intro κ _ solver _
    have hle := succProbability_searchGame_m_zero_le 2 2 (PMF.pure 0) (solver κ)
    norm_num at hle ⊢
    exact hle
  have hconc_samp : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame 2 (searchSamples 2 2 100 0) 2 (PMF.pure 0) (A κ))
      WithinPrimeSearchControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
    rw [show searchSamples 2 2 100 0 = 0 from mul_zero _]
    exact hconc2
  have hconc_amp : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame 2 (searchSamples 2 2 (searchAmpTrials 2 2 κ 4) 0) 2 (PMF.pure 0) (A κ))
      WithinPrimeSearchControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
    simp_rw [show ∀ κ, searchSamples 2 2 (searchAmpTrials 2 2 κ 4) 0 = 0 from fun _ => mul_zero _]
    exact hconc2
  obtain ⟨_, _, hsqrt⟩ := exists_controlProfile_advantage_le_sqrt_log_of_succWithin
    hn2 hm0 hq2 hN100 hw20 hD
  obtain ⟨_, _, hinv⟩ := exists_controlProfile_advantage_lt_inv_of_succWithin
    hn2 hm0 hq2 hC4 hD
  have htv_lt : (1 / 4 : ℝ) + searchToDecisionTVError 2 0 2 100 20 < 1 := by
    dsimp only [searchToDecisionTVError]
    norm_num
  have _ := hsqrt (fun _ => PMF.pure 0) hconc_samp 0 (by decide) htv_lt
  exact ⟨hsearch_rec, hinv (fun _ => PMF.pure 0) hconc_amp 0 (by decide) (by norm_num)⟩

-- Concrete `m = 0` decision security (`primeDecisionLWE_m_zero`), constant-secret separation
-- (`n = 0`), and `primeZeroSecretSolver` tightness (`n = 1, m = 0, q = 2`).
example :
    PrimeDecisionLWE (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0) ∧
    (∀ κ : ℕ, Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0) κ)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 0) (fun _ => 2) κ)
        posGapDistinguisher) = 0) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame 1 0 2 (PMF.pure 0) (A κ))
          WithinPrimeSearchControl (fun _ _ => 1 / 4)) ∧
    ¬ PrimeSearchLWE (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0) ∧
    (Game.succProbability (searchGame 1 0 2 (PMF.pure 0) (primeZeroSecretSolver (fun _ => 1) 0)) =
      (1 / 2 : ℝ≥0)) := by
  obtain ⟨B3, hB3, hzero_ref⟩ :=
    exists_controlProfile_not_primeSearchLWE_succWithin (ComputableInPolyTime.const 1)
  have hsolver_ppt : IsPPT encBits (primeZeroSecretSolver (fun _ => 1)) :=
    isPPT_primeZeroSecretSolver (ComputableInPolyTime.const 1)
  have _ := hsolver_ppt
  have hzero_search :
      ¬ PrimeSearchLWE (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0) :=
    not_primeSearchLWE_of_nonnegl_inv_pow (fun _ => 0) (fun _ => 0) (fun _ => 2)
      (fun _ => PMF.pure 0) (ComputableInPolyTime.const 0)
      (by simpa [pow_zero] using not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero)
  have hsucc_eq : Game.succProbability
      (searchGame 1 0 2 (PMF.pure 0) (primeZeroSecretSolver (fun _ => 1) 0)) = (1 / 2 : ℝ≥0) := by
    simpa [one_div] using
      succProbability_searchGame_primeZeroSecretSolver (fun _ => 1) (fun _ => 0) (fun _ => 2)
        (fun _ => PMF.pure 0) 0
  exact ⟨primeDecisionLWE_m_zero (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0),
    fun κ => by simp only [realEnsemble_m_zero_eq_uniformEnsemble, Game.advantage_self],
    ⟨B3, hB3, hzero_ref (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure 0) 0 (by norm_num)⟩,
    hzero_search, hsucc_eq⟩

-- Concrete noiseless `(1, 2, 2)` refutations (decision, range distinguisher, amplified search
-- beating `1 / 2`, and contradiction of `primeDecisionLWE_of_primeSearchLWE_controlWithin`).
example :
    (1 / 2 : ℝ≥0) ≤ Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) 0)
        (primeZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) 0))
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
        (primeZeroNoiseRangeDist (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)) ∧
    decodeZModRows 2 (encMatrix 2 2 2 (Matrix.of ![![(0 : ZMod 2), 1], ![1, 1]])) =
      [[0, 1], [1, 1]] ∧
    IsPPT encBool primeZeroNoiseFixedDist ∧
    Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) 0)
        (primeZeroNoiseFixedDist 0))
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
        (primeZeroNoiseFixedDist 0)) = (9 / 16 : ℝ≥0) ∧
    (1 / 2 : ℝ) < Game.succProbability (searchGame 1
      (searchSamples 1 2 (searchAmpTrials 1 2 0 2) 2) 2 (PMF.pure 0)
      (reduceSearchToDecisionWord 0 1 2 2 (searchAmpTrials 1 2 0 2)
        (searchAmpWidth 1 2 2 0 (searchAmpTrials 1 2 0 2)) primeZeroNoiseFixedDist)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
          (fun (D : Distinguisher) κ =>
            distinguishingGame
              (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) κ)
              (D κ))
          (fun (D : Distinguisher) κ =>
            distinguishingGame
              (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) κ)
              (D κ))
          WithinDistinguisherControl (fun _ _ => 1 / 2)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame 1 (searchSamples 1 2 (searchAmpTrials 1 2 κ 2) 2) 2 (PMF.pure 0) (A κ))
          WithinPrimeSearchControl (fun _ _ => 1 / 2)) ∧
    ¬ (∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
        ∃ ε : ℕ → ControlProfile → ℝ≥0,
          Game.SuccWithin
            (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
              searchGame 1 (M κ) 2 (PMF.pure 0) (A κ))
            WithinPrimeSearchControl ε ∧
          ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) := by
  have hrange := one_sub_le_advantage_primeZeroNoiseRangeDist
    (fun _ => 1) (fun _ => 2) (fun _ => 2) 0
  have hhalf : (1 / 2 : ℝ≥0) ≤ (1 : ℝ≥0) - ((2 : ℕ) : ℝ≥0) ^ 1 / ((2 : ℕ) : ℝ≥0) ^ 2 := by
    apply le_tsub_of_add_le_right
    norm_num
  have h43 := fortyThreeEightieths_le_searchGame_fixedZeroNoise 0
  obtain ⟨B1, hB1, hdec⟩ :=
    exists_controlProfile_not_primeDecisionLWE_indistinguishableWithin_fixedZeroNoise
  obtain ⟨B2, hB2, hsrch⟩ := exists_controlProfile_not_primeSearchLWE_fixedZeroNoise
  have hno_search : ¬ (∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      ∃ ε : ℕ → ControlProfile → ℝ≥0,
        Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame 1 (M κ) 2 (PMF.pure 0) (A κ))
          WithinPrimeSearchControl ε ∧
        ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :=
    fun hsearch => not_primeDecisionLWE_fixedZeroNoise
      (primeDecisionLWE_of_primeSearchLWE_controlWithin (fun _ => 1) (fun _ => 2) (fun _ => 2)
        (fun _ => PMF.pure 0) (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 2) hsearch)
  have hdec_rows :
      decodeZModRows 2 (encMatrix 2 2 2 (Matrix.of ![![(0 : ZMod 2), 1], ![1, 1]])) =
        [[0, 1], [1, 1]] := by
    simp only [decodeZModRows_encMatrix, List.ofFn_succ, List.ofFn_zero]
    decide
  exact ⟨hhalf.trans hrange, hdec_rows, isPPT_primeZeroNoiseFixedDist,
    advantage_primeZeroNoiseFixedDist_eq 0, by linarith, ⟨B1, hB1, hdec 0 (by norm_num)⟩,
    ⟨B2, hB2, hsrch 0 (by norm_num)⟩, hno_search⟩

end ConcreteTests

/-! ### Tests for `SearchToDecision.WorstCase` -/

section WorstCaseTests

open Filter
open scoped ENNReal

example : shiftRerandomizeRows 1 1 3 0 0 [[1, 2]] [1] [] = [[0, 2]] := by decide

private theorem posGapDistinguisher_fixedSecret_accept (s : Fin 1 → ZMod 2) :
    (Game.succProbability (distinguishingGame
      (fixedSecretEnsemble 1 1 2 (PMF.pure 0) s) posGapDistinguisher) : ℝ) =
      if s 0 = 0 then 1 else 1 / 2 := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, fixedSecretEnsemble,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  change (((sampleLaw 1 1 2 (PMF.pure 0) s).bind fun M =>
    ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = _
  have hpi : PMF.pi (fun _ : Fin 1 => PMF.pure (0 : ZMod 2)) = PMF.pure (fun _ => 0) :=
    pi_fin1_pure_zero
  simp only [sampleLaw, posGapDistinguisher_encMatrix, ProbComp.eval_pure, hpi,
    PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.uniformOfFintype_map_equiv mat11Equiv]
  simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
    PMF.pure_apply, LWE.publicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.cons_zero,
    mat11Equiv_apply, add_zero, tsum_fintype, ZMod.card]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), zero_mul, one_mul, decide_true,
    ↓reduceIte, mul_one, Nat.cast_ofNat]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (s 0) with h0 | h1
  · simp only [h0, decide_true, ↓reduceIte, mul_one, ENNReal.inv_two_add_inv_two,
      ENNReal.toReal_one]
  · simp only [h1, (by decide : (1 : ZMod 2) ≠ 0), decide_false, Bool.true_eq_false, ↓reduceIte,
      mul_zero, add_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num

private theorem posGapDistinguisher_fixedSecret_advantage (s : Fin 1 → ZMod 2) :
    (Game.advantage
      (distinguishingGame (fixedSecretEnsemble 1 1 2 (PMF.pure 0) s) posGapDistinguisher)
      (distinguishingGame (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) =
      if s 0 = 0 then 1 / 2 else 0 := by
  rw [Game.coe_advantage, posGapDistinguisher_fixedSecret_accept,
    posGapDistinguisher_uniform_accept]
  split_ifs <;> norm_num

private theorem posGapDistinguisher_goodSecretSet_half :
    goodSecretSet 1 1 2 (PMF.pure 0) posGapDistinguisher (1 / 2 : ℝ) = {0} := by
  ext s
  simp only [goodSecretSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, posGapDistinguisher_fixedSecret_advantage]
  constructor
  · intro h
    funext i
    fin_cases i
    change s 0 = 0
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    norm_num at h
  · rintro rfl
    norm_num

-- Non-vacuous Lemma 4.1 witness on `posGapDistinguisher`: exact good-secret set is `{0}`
-- (fraction `1 / 2`), exceeding Markov bounds; amplification at `C = 2, t = 2` gives `≤ 1 / 4`
-- uniform acceptance, `≥ 3 / 4` acceptance on `s = 0`, and `≥ 1 / 8` average advantage; all-secret
-- amplification at `C = 4, t = 2` gives `≥ 3 / 4` on BOTH `s = 0` and `s = 1`.
example :
    (goodSecretSet 1 1 2 (PMF.pure 0) posGapDistinguisher (1 / 2 : ℝ)).card = 1 ∧
    (1 / 8 : ℝ) ≤
      ((goodSecretSet 1 1 2 (PMF.pure 0) posGapDistinguisher (1 / 8 : ℝ)).card : ℝ) /
        ((2 : ℝ) ^ 1) ∧
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => 1) (fun _ => ampDistTrials 2 2 * 1) (fun _ => 2) 0)
      (amplifyDistinguisherWord 0 1 1 2 (ampDistTrials 2 2)
        (ampDistWidth 1 1 2 (ampDistTrials 2 2) 2) 2 (fun _ => posGapDistinguisher))) : ℝ) ≤
      1 / 4 ∧
    (3 / 4 : ℝ) ≤ Game.succProbability (distinguishingGame
      (fixedSecretEnsemble 1 (ampDistTrials 2 2 * 1) 2 (PMF.pure 0) (fun _ => 0))
      (amplifyDistinguisherWord 0 1 1 2 (ampDistTrials 2 2)
        (ampDistWidth 1 1 2 (ampDistTrials 2 2) 2) 2 (fun _ => posGapDistinguisher))) ∧
    (1 / 8 : ℝ) ≤ Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => ampDistTrials 2 2 * 1) (fun _ => 2)
          (fun _ => PMF.pure 0) 0)
        (amplifyDistinguisherWord 0 1 1 2 (ampDistTrials 2 2)
          (ampDistWidth 1 1 2 (ampDistTrials 2 2) 2) 2 (fun _ => posGapDistinguisher)))
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => ampDistTrials 2 2 * 1) (fun _ => 2) 0)
        (amplifyDistinguisherWord 0 1 1 2 (ampDistTrials 2 2)
          (ampDistWidth 1 1 2 (ampDistTrials 2 2) 2) 2 (fun _ => posGapDistinguisher))) ∧
    (∀ s : Fin 1 → ZMod 2,
      (3 / 4 : ℝ) ≤ Game.succProbability (distinguishingGame
        (fixedSecretEnsemble 1 (ampDistTrials 8 2 * 1) 2 (PMF.pure 0) s)
        (amplifyDistinguisherWord 0 1 1 2 (ampDistTrials 8 2)
          (ampDistWidth 1 1 2 (ampDistTrials 8 2) 2) 8
          (fun k w => rerandomizeDistinguisherWord k 1 1 2 (2 + 1 + 4 + 2)
            (fun _ => posGapDistinguisher) w)))) := by
  have hcard :
      (goodSecretSet 1 1 2 (PMF.pure 0) posGapDistinguisher (1 / 2 : ℝ)).card = 1 := by
    rw [posGapDistinguisher_goodSecretSet_half, Finset.card_singleton]
  have hhalf := half_le_goodSecretFraction_of_advantage (n := 1) (m := 1) (q := 2)
    (PMF.pure 0) posGapDistinguisher (ε := 1 / 4)
    (by rw [show PMF.pure (0 : ZMod 2) = pure 0 from rfl, posGapDistinguisher_advantage])
  obtain ⟨hunif, hgood⟩ := amplifyDistinguisherWord_exp_bounds (n := 1) (m := 1) (q := 2)
    (C := 2) (t := 2) (by omega) (PMF.pure 0) 0 (fun _ => posGapDistinguisher)
  have hfrac : (1 / 2 : ℝ) ≤
      ((goodSecretSet 1 1 2 (PMF.pure 0) posGapDistinguisher ((2 : ℕ) : ℝ)⁻¹).card : ℝ) /
        ((2 : ℝ) ^ 1) := by
    norm_num [hcard]
  have havg := advantage_amplifyDistinguisherWord_ge_of_goodFraction (n := 1) (m := 1) (q := 2)
    (C := 2) (t := 2) (by omega) (PMF.pure 0) 0 (fun _ => posGapDistinguisher) hfrac
  obtain ⟨_, hall⟩ := allSecret_exp_bounds_of_avg_advantage (n := 1) (m := 1) (q := 2)
    (C := 4) (t := 2) (by omega) (PMF.pure 0) 0 (fun _ => posGapDistinguisher)
    (fun k w => rerandomizeDistinguisherWord k 1 1 2 (2 + 1 + 4 + 2)
      (fun _ => posGapDistinguisher) w)
    (fun _ => rfl)
    (by
      rw [show PMF.pure (0 : ZMod 2) = pure 0 from rfl, posGapDistinguisher_advantage]
      norm_num)
  refine ⟨hcard, ?_, ?_, ?_, ?_, fun s => ?_⟩
  · norm_num at hhalf ⊢
    exact hhalf
  · norm_num at hunif ⊢
    exact hunif
  · have h := hgood (fun _ => 0) (by
      rw [posGapDistinguisher_fixedSecret_advantage]
      norm_num)
    norm_num at h ⊢
    exact h
  · norm_num at havg ⊢
    exact havg
  · have h := hall s
    norm_num at h ⊢
    exact h

-- Non-vacuous Lemma 4.2 worst-case all-secret witness on `posGapDistinguisher`:
-- both `reduceSearchToDecisionWord` and the good-secret-fraction reduction recover EVERY secret
-- `s : Fin 1 → ZMod 2` (including `s = 1`, where `posGapDistinguisher` has `0` advantage) with
-- probability `≥ 3 / 4 > 1 / 2`, and `rerandomizeSearchWord` preserves `1 / 2` up to TV.
example :
    (∀ s : Fin 1 → ZMod 2,
      let N := searchAmpTrials 1 2 2 4
      let width := searchAmpWidth 1 1 2 2 N
      (3 / 4 : ℝ) ≤ Game.succProbability (fixedSecretSearchGame 1
        (searchSamples 1 2 N 1) 2 (PMF.pure 0) s
        (reduceSearchToDecisionWord 0 1 1 2 N width
          (fun _ => posGapDistinguisher)))) ∧
    (∀ s : Fin 1 → ZMod 2,
      let t₁ := 2 + 2
      let N₁ := ampDistTrials 2 t₁
      let w₁ := ampDistWidth 1 1 2 N₁ t₁
      let D₁ : ℕ → List Bool → ProbComp Bool := fun k w =>
        amplifyDistinguisherWord k 1 1 2 N₁ w₁ 2 (fun _ => posGapDistinguisher) w
      let N₂ := searchAmpTrials 1 2 2 (2 * 2)
      let w₂ := searchAmpWidth 1 (N₁ * 1) 2 2 N₂
      (3 / 4 : ℝ) ≤ Game.succProbability (fixedSecretSearchGame 1
        (searchSamples 1 2 N₂ (N₁ * 1)) 2 (PMF.pure 0) s
        (reduceSearchToDecisionWord 0 1 (N₁ * 1) 2 N₂ w₂ D₁))) ∧
    (∀ s : Fin 1 → ZMod 2,
      (1 / 2 : ℝ) - (2 : ℝ) / 2 ^ 10 ≤ Game.succProbability (fixedSecretSearchGame 1 0 2
        (PMF.pure 0) s
        (rerandomizeSearchWord 1 0 2 10 (primeZeroSecretSolver (fun _ => 1) 0)))) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · have h := one_sub_inv_two_pow_le_reduceSearchToDecisionWord (n := 1) (m := 1) (q := 2)
      (κ := 0) (C := 4) (t := 2) (PMF.pure 0) (fun _ => posGapDistinguisher) (by omega)
      (by
        rw [show PMF.pure (0 : ZMod 2) = pure 0 from rfl, posGapDistinguisher_advantage]
        norm_num) s
    exact le_trans (by norm_num : (3 / 4 : ℝ) ≤ 1 - ((2 : ℝ) ^ 2)⁻¹) h
  · have hfrac : ((2 : ℕ) : ℝ)⁻¹ ≤
        ((goodSecretSet 1 1 2 (PMF.pure 0) posGapDistinguisher ((2 : ℕ) : ℝ)⁻¹).card : ℝ) /
          ((2 : ℝ) ^ 1) := by
      rw [show ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num,
        posGapDistinguisher_goodSecretSet_half, Finset.card_singleton]
      norm_num
    have h := one_sub_inv_two_pow_le_reduceSearchFromGoodFractionWord (n := 1) (m := 1) (q := 2)
      (κ := 0) (C_gap := 2) (C_frac := 2) (t := 2) (PMF.pure 0) (fun _ => posGapDistinguisher)
      (by omega) (by omega) hfrac
      (fun k w => amplifyDistinguisherWord k 1 1 2 (ampDistTrials 2 (2 + 2))
        (ampDistWidth 1 1 2 (ampDistTrials 2 (2 + 2)) (2 + 2)) 2 (fun _ => posGapDistinguisher) w)
      (fun _ => rfl) s
    dsimp only at h ⊢
    exact le_trans (by norm_num : (3 / 4 : ℝ) ≤ 1 - ((2 : ℝ) ^ 2)⁻¹) h
  · have h := succProbability_fixedSecretSearchGame_rerandomizeSearchWord (n := 1) (m := 0) (q := 2)
      (width := 10) (PMF.pure 0) (primeZeroSecretSolver (fun _ => 1) 0) s
    rw [succProbability_searchGame_primeZeroSecretSolver (fun _ => 1) (fun _ => 0) (fun _ => 2)
      (fun _ => PMF.pure 0) 0] at h
    refine le_trans (le_of_eq ?_) h
    norm_num

private theorem succProbability_searchGame_uniformNoise_le (n m : ℕ)
    (solver : List Bool → ProbComp (List Bool)) :
    (Game.succProbability (searchGame n m 2 (PMF.uniformOfFintype (ZMod 2)) solver) : ℝ) ≤
      ((2 : ℝ) ^ n)⁻¹ := by
  classical
  have hlaw : searchGame n m 2 (PMF.uniformOfFintype (ZMod 2)) solver =
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod 2))).bind fun P =>
        ProbComp.eval (solver (encMatrix m (n + 1) 2 P))).bind fun guess =>
          (PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s =>
            PMF.pure (decide (guess = encZModVec n 2 s)) := by
    simp only [searchGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pi_uniformOfFintype]
    have h1 (s : Fin n → ZMod 2) :
        ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod 2))).bind fun A =>
          (PMF.uniformOfFintype (Fin m → ZMod 2)).bind fun e =>
            (ProbComp.eval (solver (encMatrix m (n + 1) 2 (LWE.publicMatrix A s e)))).bind
              fun guess => PMF.pure (decide (guess = encZModVec n 2 s))) =
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod 2))).bind fun P =>
          (ProbComp.eval (solver (encMatrix m (n + 1) 2 P))).bind fun guess =>
            PMF.pure (decide (guess = encZModVec n 2 s)) := by
      rw [← uniform_bind_publicMatrix s]
      simp only [PMF.bind_bind, PMF.pure_bind]
    simp_rw [h1]
    rw [PMF.bind_comm]
    simp only [PMF.bind_bind]
    exact congrArg _ (funext fun P => PMF.bind_comm _ _ _)
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
  have hle_enn : searchGame n m 2 (PMF.uniformOfFintype (ZMod 2)) solver true ≤
      ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hlaw, PMF.bind_apply]
    calc ∑' guess, ((PMF.uniformOfFintype _).bind fun P =>
            ProbComp.eval (solver (encMatrix m (n + 1) 2 P))) guess *
            ((PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s =>
              PMF.pure (decide (guess = encZModVec n 2 s))) true
        ≤ ∑' guess, ((PMF.uniformOfFintype _).bind fun P =>
            ProbComp.eval (solver (encMatrix m (n + 1) 2 P))) guess *
            ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun guess => mul_le_mul_right ?_ _
          rw [PMF.bind_apply, tsum_fintype]
          simp only [PMF.uniformOfFintype_apply, hcard, ← Finset.mul_sum]
          have hsum_le : (∑ s : Fin n → ZMod 2,
              PMF.pure (decide (guess = encZModVec n 2 s)) true) ≤ 1 := by
            by_cases hex : ∃ s₀ : Fin n → ZMod 2, guess = encZModVec n 2 s₀
            · obtain ⟨s₀, rfl⟩ := hex
              rw [Finset.sum_eq_single s₀]
              · simp
              · intro s _ hs
                simp [PMF.pure_apply, show encZModVec n 2 s₀ ≠ encZModVec n 2 s from
                  fun h => hs ((encZModVec n 2).injective h).symm]
              · exact fun hmem => (hmem (Finset.mem_univ s₀)).elim
            · rw [Finset.sum_eq_zero]
              · exact zero_le
              · exact fun s _ => by
                  simp [PMF.pure_apply, show guess ≠ encZModVec n 2 s from fun h => hex ⟨s, h⟩]
          simpa only [mul_one] using mul_le_mul_right hsum_le (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹)
      _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability]
  have hreal := ENNReal.toReal_mono
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by positivity))) hle_enn
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat] using hreal

-- Two-sided non-vacuity of asymptotic `exists_worstCaseSolver_of_nonnegl_advantage`:
-- (1) at `(1, 1, 2, 2, PMF.pure 0)`, `posGapDistinguisher` yields an overwhelming PPT
--     worst-case solver succeeding with probability `≥ 1 - 2 ^ (-2)` for infinitely many `κ`;
-- (2) at growing dimension `n κ = κ, q κ = 2, t κ = κ` with uniform noise, NO uniform PPT solver
--     can succeed with probability `≥ 1 - 2 ^ (-κ)` across all `s` for infinitely many `κ`,
--     so `PrimeDecisionLWE id id (fun _ => 2) uniform` holds constructively.
example :
    (∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ solver : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits solver ∧
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin 1 → ZMod 2,
          1 - ((2 : ℝ) ^ 2)⁻¹ ≤
            Game.succProbability (fixedSecretSearchGame 1 (M κ) 2 (PMF.pure 0) s (solver κ))) ∧
    PrimeDecisionLWE id id (fun _ => 2) (fun _ => PMF.uniformOfFintype (ZMod 2)) := by
  have hD : IsPPT encBool (fun _ => posGapDistinguisher) :=
    (ComputableInPolyTime.decide_or
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 0]]))))
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 1]]))))).isPPTOn
  refine ⟨exists_worstCaseSolver_of_nonnegl_advantage (fun _ => 1) (fun _ => 1) (fun _ => 2)
      (fun _ => 2) (fun _ => PMF.pure 0) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const 2) _ hD ?_, ?_⟩
  · intro hneg
    have heq : (fun κ => Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) κ)
          posGapDistinguisher)
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
          posGapDistinguisher)) = fun _ => (4⁻¹ : ℝ≥0) := by
      funext κ
      apply NNReal.coe_injective
      change (Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
          posGapDistinguisher)
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
          posGapDistinguisher) : ℝ) = ((4⁻¹ : ℝ≥0) : ℝ)
      rw [posGapDistinguisher_advantage]
      norm_num
    rw [heq] at hneg
    exact not_negligible_const (by norm_num) hneg
  intro adversary hadversary
  by_contra hnonnegl
  obtain ⟨M, hM, solver, hsolver, hfreq⟩ :=
    exists_worstCaseSolver_of_nonnegl_advantage id id (fun _ => 2) id
      (fun _ => PMF.uniformOfFintype (ZMod 2)) (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.const 2) (by fun_prop) adversary hadversary hnonnegl
  obtain ⟨κ, hall, hκ⟩ := (hfreq.and_eventually (eventually_ge_atTop 2)).exists
  have hle := succProbability_searchGame_uniformNoise_le κ (M κ) (solver κ)
  have hge : 1 - ((2 : ℝ) ^ κ)⁻¹ ≤
      Game.succProbability (searchGame κ (M κ) 2 (PMF.uniformOfFintype (ZMod 2)) (solver κ)) := by
    rw [searchGame_eq_bind_fixedSecretSearchGame]
    exact NNReal.coe_le_coe.mpr <| Game.le_succProbability_bind_of_support
      (PMF.uniformOfFintype (Fin κ → ZMod 2))
      (fun s => fixedSecretSearchGame κ (M κ) 2 (PMF.uniformOfFintype (ZMod 2)) s (solver κ))
      (c := ⟨1 - ((2 : ℝ) ^ κ)⁻¹, sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩)
      fun s _ => NNReal.coe_le_coe.mp (by
        change 1 - ((2 : ℝ) ^ κ)⁻¹ ≤ _
        simpa only [id] using hall s)
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ κ := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hinv : ((2 : ℝ) ^ κ)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow
  linarith

-- Non-unary binary (`encNat`) modulus `q κ = 2 ^ κ` PPT certificates for `rerandomize*Word`.
example :
    IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool =>
      rerandomizeDistinguisherWord p.1 1 1 (2 ^ p.1) (p.1 + 1)
        (fun _ => posGapDistinguisher) p.2) ∧
    IsPPT encBool (fun κ w =>
      rerandomizeDistinguisherWord κ 1 1 (2 ^ κ) (κ + 1) (fun _ => posGapDistinguisher) w) ∧
    IsPPTOn (encProd encUnary encBits) encBits (fun p : ℕ × List Bool =>
      rerandomizeSearchWord 1 1 (2 ^ p.1) (p.1 + 1) (primeZeroSecretSolver (fun _ => 1) p.1) p.2) ∧
    IsPPT encBits (fun κ w =>
      rerandomizeSearchWord 1 1 (2 ^ κ) (κ + 1) (primeZeroSecretSolver (fun _ => 1) κ) w) := by
  have hD : IsPPT encBool (fun _ => posGapDistinguisher) :=
    (ComputableInPolyTime.decide_or
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 0]]))))
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const (encMatrix 1 2 2 (Matrix.of ![![0, 1]]))))).isPPTOn
  have hq : ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) (by fun_prop)
  have hS : IsPPT encBits (primeZeroSecretSolver (fun _ => 1)) :=
    isPPT_primeZeroSecretSolver (ComputableInPolyTime.const 1)
  have hDon : IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool =>
      rerandomizeDistinguisherWord p.1 1 1 (2 ^ p.1) (p.1 + 1)
        (fun _ => posGapDistinguisher) p.2) :=
    isPPTOn_rerandomizeDistinguisherWord (by fun_prop) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 1)
      (hq.comp' (ComputableInPolyTime.fst encUnary encBits)) (by realize_ppt)
      (ComputableInPolyTime.snd encUnary encBits) hD
  have hSon : IsPPTOn (encProd encUnary encBits) encBits (fun p : ℕ × List Bool =>
      rerandomizeSearchWord 1 1 (2 ^ p.1) (p.1 + 1)
        (primeZeroSecretSolver (fun _ => 1) p.1) p.2) :=
    isPPTOn_rerandomizeSearchWord (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
      (hq.comp' (ComputableInPolyTime.fst encUnary encBits)) (by realize_ppt)
      (ComputableInPolyTime.snd encUnary encBits)
      (IsPPTOn.preprocess hS
        (prepare := fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2))
        (by realize_ppt))
  refine ⟨hDon,
    isPPT_rerandomizeDistinguisherWord (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 1) hq (by realize_ppt) hD,
    hSon,
    isPPT_rerandomizeSearchWord (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 1) hq (by realize_ppt) hS⟩

-- Two-sided non-vacuous witness for the `PrimeDecisionLWE` contrapositive wrappers:
-- (1) `exists_worstCaseSearchSolver_of_not_primeDecisionLWE` produces an overwhelming fixed-secret
--     solver from `not_primeDecisionLWE_fixedZeroNoise`;
-- (2) `primeDecisionLWE_of_worstCaseSearch` concludes `PrimeDecisionLWE` under uniform noise.
example :
    (∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ solver : ℕ → List Bool → ProbComp (List Bool), IsPPT encBits solver ∧
        ∃ᶠ κ : ℕ in atTop, ∀ s : Fin 1 → ZMod 2,
          1 - ((2 : ℝ) ^ 2)⁻¹ ≤
            Game.succProbability (fixedSecretSearchGame 1 (M κ) 2 (PMF.pure 0) s (solver κ))) ∧
    PrimeDecisionLWE id id (fun _ => 2) (fun _ => PMF.uniformOfFintype (ZMod 2)) := by
  refine ⟨exists_worstCaseSearchSolver_of_not_primeDecisionLWE (fun _ => 1) (fun _ => 2)
      (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 2)
      not_primeDecisionLWE_fixedZeroNoise, ?_⟩
  refine primeDecisionLWE_of_worstCaseSearch id id (fun _ => 2) id
    (fun _ => PMF.uniformOfFintype (ZMod 2)) (by fun_prop) (by fun_prop)
    (ComputableInPolyTime.const 2) (by fun_prop) fun M _ solver _ => ?_
  filter_upwards [eventually_ge_atTop 2] with κ hκ
  have hle := succProbability_searchGame_uniformNoise_le κ (M κ) (solver κ)
  by_contra hnot
  push Not at hnot
  have hge : 1 - ((2 : ℝ) ^ κ)⁻¹ ≤
      Game.succProbability
        (searchGame κ (M κ) 2 (PMF.uniformOfFintype (ZMod 2)) (solver κ)) := by
    rw [searchGame_eq_bind_fixedSecretSearchGame]
    exact NNReal.coe_le_coe.mpr <| Game.le_succProbability_bind_of_support
      (PMF.uniformOfFintype (Fin κ → ZMod 2))
      (fun s => fixedSecretSearchGame κ (M κ) 2 (PMF.uniformOfFintype (ZMod 2)) s (solver κ))
      (c := ⟨1 - ((2 : ℝ) ^ κ)⁻¹, sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩)
      fun s _ => NNReal.coe_le_coe.mp (by
        change 1 - ((2 : ℝ) ^ κ)⁻¹ ≤ _
        simpa only [id] using hnot s)
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ κ := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ κ := pow_le_pow_right₀ (by norm_num) hκ
  have hinv : ((2 : ℝ) ^ κ)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow
  linarith

end WorstCaseTests

end CslibFrontierTests.Crypto.LWESearchToDecision

end

namespace CslibFrontierTests.Crypto.Merged.LWETrapdoorFRD

open Cslib.Crypto.LWE.Trapdoor Polynomial

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]; decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- For `n = 2` and `f = X ^ 2 + X + 1`: at `w = 10`, distinct tags have invertible FRD
difference, nonzero tags are invertible, and `frdMatrix 10 f 0 = 0`; at `w = 0`, distinct tags
still have invertible difference (`ZMod 1` is subsingleton). -/
example :
    (∀ u v : Fin 2 → ZMod 2, u ≠ v →
      IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u - frdMatrix 10 (X ^ 2 + X + 1) v)) ∧
    (∀ u : Fin 2 → ZMod 2, u ≠ 0 → IsUnit (frdMatrix 10 (X ^ 2 + X + 1) u)) ∧
    (∀ u v : Fin 2 → ZMod 2, u ≠ v →
      IsUnit (frdMatrix 0 (X ^ 2 + X + 1) u - frdMatrix 0 (X ^ 2 + X + 1) v)) ∧
    frdMatrix 10 (X ^ 2 + X + 1) (0 : Fin 2 → ZMod 2) = 0 :=
  ⟨fun _ _ huv => frdMatrix_sub_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one huv,
   fun _ hu => frdMatrix_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one hu,
   fun _ _ huv => frdMatrix_sub_isUnit irreducible_X_sq_add_X_add_one
      natDegree_X_sq_add_X_add_one huv,
   frdMatrix_zero⟩

/-- Concrete executable FRD evaluation and Fermat+Hensel inversion over `ZMod (2 ^ w)`:
for `n = 2`, `f = X ^ 2 + X + 1`, `w = 4` (tag `[false, true]`, yielding the non-diagonal
companion matrix `[[0, 1], [1, 1]]` whose inverse over `ZMod 16` is `[[15, 1], [1, 0]]`), and
for `n = 3`, `f = X ^ 3 + X + 1`, `w = 3` (tag `[true, false, true]` over `ZMod 8`):
`H * frdInvWord H = 1` as exact binary matrix words, and `w = 0` yields the empty word. -/
private def frd2H : List Bool :=
  frdMatrixWord 2 4 [true, true] [false, true]

private def frd2Id : List Bool :=
  Cslib.Matrix.buildBinary 2 2 4 fun i j => if i == j then 1 else 0

private def frd3H : List Bool :=
  frdMatrixWord 3 3 [true, true, false] [true, false, true]

private def frd3Id : List Bool :=
  Cslib.Matrix.buildBinary 3 3 3 fun i j => if i == j then 1 else 0

example :
    frd2H ≠ frd2Id ∧
    frd2H.length = 2 * 2 * 4 ∧
    Cslib.Matrix.mulBinary 2 2 2 4 frd2H (frdInvWord 2 4 frd2H) = frd2Id ∧
    Cslib.Matrix.mulBinary 2 2 2 4 (frdInvWord 2 4 frd2H) frd2H = frd2Id ∧
    frd3H ≠ frd3Id ∧
    Cslib.Matrix.mulBinary 3 3 3 3 frd3H (frdInvWord 3 3 frd3H) = frd3Id ∧
    frdInvWord 2 0 [] = [] := by
  decide

end CslibFrontierTests.Crypto.Merged.LWETrapdoorFRD
