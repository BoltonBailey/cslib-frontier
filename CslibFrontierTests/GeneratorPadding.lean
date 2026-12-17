/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.GeneratorPaddingConcrete
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.Pseudoentropy.Generator
import CslibFrontier.Crypto.Computational.UniformChoice
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum

/-!
Common-length padding, arbitrary certified callbacks, and indexed entropy-grid clients.
-/

namespace CslibFrontierTests.GeneratorPadding

open Cslib Cslib.Probability Cslib.BitString Cslib.Crypto Cslib.Crypto.Pseudoentropy
  Turing.MultiTapeTM

-- A polynomial bound holds for every allowed index without computing an index selector.
example : ∃ c d : ℕ, ∀ n i, i < n + 1 → (n + i) ^ 2 ≤ c * (n + 1) ^ d :=
  ComputableInPolyTime.indexed_polynomial_bound (by polytime) (by fun_prop)

-- The grid parameters and entry index may all depend on the ordinary functional input.
example : ComputableInPolyTime (fun p : ℕ × ℕ =>
    (EntropyGrid.seedLength p.1 (p.1 + 1) (p.2 + 1) p.1 p.2,
      EntropyGrid.outputLength p.1 (p.1 + 1) (p.2 + 1) p.1 p.2))
    (encProd encUnary encUnary) (encProd encUnary encUnary) := by polytime

example : ComputableInPolyTime (fun p : ℕ × List Bool =>
    EntropyGrid.generate p.1 2 1 3 p.1 (fun seed => (seed.take 1, seed.getD 1 false)) p.2)
    (encProd encUnary encBits) encBits := by polytime

example (generator : ℕ → List Bool → List Bool)
    (hgenerator : ComputableInPolyTime (fun p => generator p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      GeneratorPadding.generate p.1 (p.1 + 3) (generator p.1) p.2)
      (encProd encUnary encBits) encBits := by
  fail_if_success (clear hgenerator; polytime)
  polytime

-- The same slicing program also works through the framed list encoding.
example : ComputableInPolyTime (fun seed : List Bool =>
    ((seed.take 2 ++ [true]) ++ seed.drop 2).take 5) (encList encBool) encBits := by polytime

example (adversary : ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool =>
      GeneratorPadding.test p.1 (p.1 + 3) (adversary p.1) p.2) := by
  fail_if_success (clear hadversary; ppt)
  ppt

example (adversary : ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool => do
      let padding ← sampleList ((p.1 + 3) - p.1)
      adversary p.1 ((p.2 ++ padding).take (p.1 + 4))) := by ppt

private def extend (seed : List Bool) : List Bool := seed ++ [true]

private theorem extend_expands (seed : List Bool) : seed.length < (extend seed).length := by
  simp [extend]

-- This concrete expanding function is for accounting tests, with no security assumption.
example (seed : List Bool) (hseed : seed.length = 4) :
    (GeneratorPadding.generate 2 4 extend seed).length = 5 :=
  GeneratorPadding.length_generate (by decide)
    (fun seed h => by simpa only [h] using extend_expands seed) hseed

example : GeneratorPadding.generate 2 4 extend [false, true, true, false] =
    [false, true, true, true, false] := by decide

example : GeneratorPadding.generate 2 2 extend [true, false] = [true, false, true] := by decide

example : GeneratorPadding.generate 0 0 extend [] = [true] := by decide

example : GeneratorPadding.generate 2 4 extend [] = [true] := by decide

-- Every entry of a concrete polynomial-size grid fits one increasing efficient schedule.
example : ∃ common : ℕ → ℕ, ComputableInPolyTime common encUnary encUnary ∧
    StrictMono common ∧ (∀ n, n + 1 ≤ common n) ∧
    ∀ n index, index < EntropyGrid.size (n + 1) (16 * (n + 7)) →
      EntropyGrid.seedLength n (n + 1) 2 (16 * (n + 7)) index ≤ common n := by
  obtain ⟨common, hcommon, hmono, hself, hbound⟩ :=
    EntropyGrid.exists_common_seedLength
      (sourceBits := fun n => n + 1) (observationBound := fun _ => 2)
      (densityBound := fun n => 16 * (n + 7)) (by polytime) (by polytime) (by polytime)
  exact ⟨common, hcommon, hmono, hself, hbound⟩

section ConcreteBounds

open Cslib.Crypto.GeneratorPadding Probability.ControlTime
open scoped NNReal ENNReal

private def headFalseGen (seed : List Bool) : List Bool :=
  false :: seed

private def headFalseDist : Distinguisher :=
  fun _ word => pure (word.getD 0 true == false)

private def lengthCheckDist (targetLen : ℕ → ℕ) : Distinguisher :=
  fun n word => pure (decide (word.length = targetLen n))

private theorem closeTo_headFalseGen (seedBits : ℕ) :
    CloseTo ((uniformList seedBits).map headFalseGen) (uniformList (seedBits + 1))
      (1 / 2 : ℝ≥0) := by
  refine (CloseTo.of_one_sub_mul_le fun b => ?_).symm
  have hhalf : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
      rw [one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, one_div]
    rw [hcoe, ENNReal.sub_half ENNReal.one_ne_top, one_div]
  rw [hhalf, uniformList_succ, PMF.bind_apply]
  have hf : (PMF.uniformOfFintype Bool) false = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  calc
    (2 : ℝ≥0∞)⁻¹ * ((uniformList seedBits).map headFalseGen) b =
        (PMF.uniformOfFintype Bool) false * ((uniformList seedBits).map (List.cons false)) b := by
      rw [hf]; rfl
    _ ≤ ∑' bit : Bool, (PMF.uniformOfFintype Bool) bit *
        ((uniformList seedBits).map (List.cons bit)) b :=
      le_tsum (f := fun bit : Bool => (PMF.uniformOfFintype Bool) bit *
        ((uniformList seedBits).map (List.cons bit)) b) false

private theorem distinguishingGame_map_pure_eq {n : ℕ} {g : List Bool → List Bool}
    {f : List Bool → Bool} {c : Bool}
    (h : ∀ w ∈ (uniformList n).support, f (g w) = c) :
    distinguishingGame ((uniformList n).map g) (fun w => pure (f w)) = PMF.pure c := by
  simp only [distinguishingGame_eq_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.bind_map, Function.comp_def]
  have hconst : (uniformList n).map (fun w => f (g w)) =
      (uniformList n).map (Function.const _ c) :=
    Probability.PMF.map_congr_on_support _ _ _ h
  change (uniformList n).map (fun w => f (g w)) = _
  rw [hconst, PMF.map_const]

private theorem isPPT_headFalseDist : IsPPT encBool headFalseDist := by
  have hdet : ComputableInPolyTime (fun x : ℕ × List Bool => x.2.getD 0 true == false)
      (encProd encUnary encBits) encBool := by
    realize_ppt
  exact hdet.isPPTOn

private theorem isPPT_lengthCheckFive : IsPPT encBool (lengthCheckDist (fun _ => 5)) := by
  have hdet : ComputableInPolyTime (fun x : ℕ × List Bool => decide (x.2.length = 5))
      (encProd encUnary encBits) encBool := by
    realize_ppt
  exact hdet.isPPTOn

example :
    (∀ (n : ℕ) (b : ControlProfile), b.states = 0 →
      ¬ WithinDistinguisherControl n b headFalseDist) ∧
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        ((uniformList 4).map (GeneratorPadding.generate 2 4 headFalseGen)) (adversary n))
      (fun adversary n => distinguishingGame (uniformList 5) (adversary n))
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    (∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ n, WithinDistinguisherControl n b headFalseDist) ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          ((uniformList 4).map (GeneratorPadding.generate 2 4 headFalseGen)) (adversary n))
        (fun adversary n => distinguishingGame (uniformList 5) (adversary n))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) := by
  have hs : ComputableInPolyTime (fun _ : ℕ => (2 : ℕ)) encUnary encUnary := by polytime
  have hc : ComputableInPolyTime (fun _ : ℕ => (4 : ℕ)) encUnary encUnary := by polytime
  have hraw : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame ((uniformList 2).map headFalseGen) (adversary n))
      (fun adversary n => distinguishingGame (uniformList 3) (adversary n))
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) := fun n _ adv _ =>
    Game.advantage_bind_le_of_closeTo (closeTo_headFalseGen 2) _
  obtain ⟨_, _, _, _, _, _, hctrl⟩ :=
    indistinguishableWithin_of_control (seedBits := fun _ => 2) (outputBits := fun _ => 3)
      (commonBits := fun _ => 4) hs hc (fun _ => by decide) (fun _ => by decide) hraw
  obtain ⟨b1, hb1, hw1⟩ := exists_withinControlProfile_of_isPPTOn isPPT_headFalseDist
  have hreal :
      distinguishingGame ((uniformList 4).map (GeneratorPadding.generate 2 4 headFalseGen))
        (headFalseDist 0) = PMF.pure true :=
    distinguishingGame_map_pure_eq fun _ _ => by simp [GeneratorPadding.generate, headFalseGen]
  have hideal : distinguishingGame (uniformList 5) (headFalseDist 0) =
      PMF.uniformOfFintype Bool := by
    have hdec : ∀ (bit : Bool) (tail : List Bool),
        ((bit :: tail).getD 0 true == false) = !bit := fun bit _ => by
      cases bit <;> rfl
    rw [uniformList_succ]
    simp only [distinguishingGame_eq_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, headFalseDist, hdec, PMF.bind_const]
    change (PMF.uniformOfFintype Bool).map (fun x : Bool => !x) = _
    exact PMF.uniformOfFintype_map_equiv ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
  have hadvHalf : Game.advantage
      (distinguishingGame ((uniformList 4).map (GeneratorPadding.generate 2 4 headFalseGen))
        (headFalseDist 0))
      (distinguishingGame (uniformList 5) (headFalseDist 0)) = (1 / 2 : ℝ≥0) := by
    rw [hreal, hideal, Game.advantage_pure_true_left, Game.failProbability_eq]
    apply NNReal.eq
    have htrue : (PMF.uniformOfFintype Bool true).toReal = 1 / 2 := by
      rw [PMF.uniformOfFintype_apply, Fintype.card_bool]
      norm_num
    rw [NNReal.coe_sub (Game.succProbability_le_one _), Game.coe_succProbability, htrue]
    norm_num
  refine ⟨fun n b hb h => ?_, hctrl,
    ⟨b1, hb1, hw1, Game.IndistinguishableWithin.not_of_lt 0 b1 headFalseDist (hw1 0) ?_⟩⟩
  · rw [WithinDistinguisherControl, WithinControlProfile,
      WithinGlobalControlProfile, hb] at h
    exact not_computesInControlTimeOn_zero_states h
  · rw [hadvHalf]; norm_num

example :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ n, WithinDistinguisherControl n b (lengthCheckDist (fun _ => 5))) ∧
      ¬ Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame
          ((uniformList 4).map (GeneratorPadding.generate 2 4 id)) (adversary n))
        (fun adversary n => distinguishingGame (uniformList 5) (adversary n))
        WithinDistinguisherControl (fun _ _ => (9 / 10 : ℝ≥0)) := by
  obtain ⟨b2, hb2, hw2⟩ := exists_withinControlProfile_of_isPPTOn isPPT_lengthCheckFive
  have hreal : distinguishingGame ((uniformList 4).map (GeneratorPadding.generate 2 4 id))
      (lengthCheckDist (fun _ => 5) 0) = PMF.pure false :=
    distinguishingGame_map_pure_eq fun seed hseed => by
      have hlen := length_of_mem_support_uniformList hseed
      have htake : (GeneratorPadding.generate 2 4 id seed).length = 4 := by
        simp [GeneratorPadding.generate, List.take_append_drop, hlen]
      simp [htake]
  have hideal : distinguishingGame (uniformList 5) (lengthCheckDist (fun _ => 5) 0) =
      PMF.pure true := by
    rw [← PMF.map_id (uniformList 5)]
    exact distinguishingGame_map_pure_eq fun w hw => by
      simp [length_of_mem_support_uniformList hw]
  refine ⟨b2, hb2, hw2,
    Game.IndistinguishableWithin.not_of_lt 0 b2 (lengthCheckDist (fun _ => 5)) (hw2 0) ?_⟩
  rw [hreal, hideal, Game.advantage_pure_false_left]
  simp [Game.succProbability]
  norm_num

end ConcreteBounds

end CslibFrontierTests.GeneratorPadding

/-! ### Nonmonotone reindexing schedules and uniform calibration -/

namespace CslibFrontierTests.GeneratorReindex

open Cslib Cslib.Crypto Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def schedule (n : ℕ) : ℕ := if n % 2 = 0 then n + 3 else n + 1

example : schedule 1 < schedule 0 := by decide

example : ∀ n, n + 1 ≤ schedule n := by
  intro n
  unfold schedule
  split_ifs <;> lia

example : GeneratorReindex.parameter schedule 0 = 0 := by decide
example : GeneratorReindex.parameter schedule 3 = 1 := by decide
example : GeneratorReindex.parameter schedule 4 = 3 := by decide

example : ComputableInPolyTime (GeneratorReindex.parameter schedule) encUnary encUnary := by
  apply GeneratorReindex.isPolyTime_parameter
  · unfold schedule
    fun_prop
  · fun_prop

example : GeneratorReindex.generate schedule (fun _ seed => seed ++ [true]) [] =
    [false] := by decide

example : GeneratorReindex.generate schedule (fun _ seed => seed ++ [true]) [true, false] =
    [true, false, false] := by decide

example : GeneratorReindex.generate schedule (fun _ seed => seed ++ [true])
    [false, true, false] = [false, true, true, false] := by decide

example : ComputableInPolyTime
    (GeneratorReindex.generate schedule (fun _ seed => seed ++ [true])) encBits encBits := by
  apply GeneratorReindex.isPolyTime_generate
  · unfold schedule
    fun_prop
  · fun_prop

example (real ideal challenge : ℕ → ProbComp Bool)
    (hreal : IsPPTOn encUnary encBool real)
    (hideal : IsPPTOn encUnary encBool ideal)
    (hchallenge : IsPPTOn encUnary encBool challenge) :
    IsPPTOn encUnary encBool (fun n => calibratedTest (real n) (ideal n) (challenge n)) := by
  fail_if_success (clear hreal; ppt)
  fail_if_success (clear hideal; ppt)
  fail_if_success (clear hchallenge; ppt)
  ppt

private def signedTest (index : ℕ) (word : List Bool) : ProbComp Bool :=
  pure (if index = 0 then word.headD false else !word.headD false)

example : Game.advantage
    (ProbComp.eval (pure [true] >>=
      UniformChoice.test 1 (pure [true]) (pure [false]) signedTest))
    (ProbComp.eval (pure [false] >>=
      UniformChoice.test 1 (pure [true]) (pure [false]) signedTest)) =
    1 := by
  rw [UniformChoice.advantage_eq]
  change (∑ i : Fin 2, _) / 2 = 1
  norm_num [Fin.sum_univ_two, signedTest, Game.advantage, Game.succProbability,
    ProbComp.eval_bind, ProbComp.eval_pure]

example (adversary : ℕ → ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd (encProd encUnary encUnary) encBits) encBool
      (fun p => adversary p.1.1 p.1.2 p.2)) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n index, index ≤ n + 2 →
      Game.advantage (ProbComp.eval (sampleList n >>= adversary n index))
        (ProbComp.eval (sampleList n >>= adversary n index)) ≤ ε n := by
  apply ComputationallyIndistinguishable.uniform_bound
    (ComputationallyIndistinguishable.refl _) (by ppt) (by ppt) (by fun_prop)
      adversary hadversary

example : IsPPTOn (encProd encUnary encBits) encBool (fun p =>
    UniformChoice.test (p.1 + p.2.length) (sampleList p.1) (pure p.2)
      (fun index word => pure (decide (index ≤ word.length))) p.2.reverse) := by
  ppt

end CslibFrontierTests.GeneratorReindex

/-! ### XOR combination with captured programs -/

namespace CslibFrontierTests.GeneratorXor

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

example : listXor 4 [[true, false], [true, true, true], []] =
    [false, true, true, false] := by decide
example : listXor 3 [] = [false, false, false] := by decide
example : listXor 0 [[true], [false, true]] = [] := by decide

example : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
    listXor (p.1 + 1) (p.2.reverse ++ [[true]]))
    (encProd encUnary (encList encBits)) encBits := by fun_prop

example : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
    listXor (p.1 + 1) (p.2.map fun row => row.reverse))
    (encProd encUnary (encList (encList encBool))) encBits := by polytime

private def candidate (index : ℕ) (seed : List Bool) : List Bool :=
  seed ++ [decide (index = 0)]

example : GeneratorXor.generate 2 2 3 candidate [true, false, false, true] =
    [true, true, true] := by decide
example : GeneratorXor.generate 2 2 3 candidate [] = [false, false, true] := by decide
example : GeneratorXor.generate 0 2 3 candidate [true, false] =
    [false, false, false] := by decide
example : GeneratorXor.generate 2 0 2 candidate [] = [true, false] := by decide
example : GeneratorXor.generate 2 2 0 candidate [true] = [] := by decide

example (generator : ℕ → ℕ → List Bool → List Bool)
    (hgenerator : ComputableInPolyTime (fun p => generator p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      GeneratorXor.generate (p.1 + 1) (p.1 + 2) (p.1 + 3) (generator p.1) p.2.reverse)
      (encProd encUnary encBits) encBits := by
  fail_if_success (clear hgenerator; polytime)
  polytime

example : ComputableInPolyTime (fun p : ℕ × List Bool =>
    listXor (p.1 + 3) ((List.range (p.1 + 1)).map fun i =>
      listRow (p.1 + 2) i p.2 ++ [decide (i = 0)]))
    (encProd encUnary encBits) encBits := by fun_prop

example (generator : ℕ → ℕ → List Bool → List Bool)
    (adversary : ℕ → List Bool → ProbComp Bool)
    (hgenerator : ComputableInPolyTime (fun p => generator p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encBits) encBool (fun p : ℕ × List Bool =>
      GeneratorXor.test (p.1 + 1) (p.1 + 2) (p.1 + 3) (generator p.1) p.1
        (adversary p.1) p.2.reverse) := by
  fail_if_success (clear hgenerator; ppt)
  fail_if_success (clear hadversary; ppt)
  ppt

example (adversary : ℕ → List Bool → ProbComp Bool)
    (hadversary : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary (encList encBool)) encBool (fun p : ℕ × List Bool =>
      GeneratorXor.test (p.1 + 1) 2 3 (fun i seed => seed ++ [decide (i = p.1)]) 0
        (adversary p.1) (p.2.reverse ++ [false])) := by ppt

end CslibFrontierTests.GeneratorXor
