/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Tactic.UniformRelabel

/-!
# Guessing a hidden bit

A distinguishing game between two experiments `e false` and `e true` has a bit-guessing form:
draw a uniform hidden bit `b`, run `e b` and win when the output equals `b`.
`Experiment.guessBit e` is that experiment. The distinguishing advantage is twice the bias of the
bit-guessing experiment over a fair coin, and a guess that does not depend on the hidden bit is
right with probability exactly one half.

## Main definitions

* `Cslib.Crypto.Experiment.guessBit`: the bit-guessing form of a pair of experiments.

## Main results

* `Cslib.Crypto.Game.succProbability_uniform_bool_beq`: the success probability of guessing a
  uniform hidden bit with the output of `g bit`.
* `Cslib.Crypto.Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq`: the advantage
  between `g false` and `g true` is twice the guessing advantage of the hidden-bit game.
* `Cslib.Crypto.Game.uniform_bool_bind_map_beq_const`: a guess drawn independently of the hidden
  bit leaves the outcome uniform.
* `Cslib.Crypto.Game.advantage_pure_true_uniformBool`: comparing certain acceptance with a fair
  coin gives advantage `2⁻¹`.
* `Cslib.Crypto.Game.advantage_cond_uniform_bool_xor`: pushing a uniform hidden-bit XOR inside a
  shared aborting gate preserves `Game.advantage`.
* `Cslib.Crypto.Experiment.eval_guessBit`,
  `Cslib.Crypto.Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit`: the same facts for
  experiments.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

namespace Game

/-- For any Boolean-indexed family of games `g : Bool → Game`, sampling a uniform hidden bit
`bit ← PMF.uniformOfFintype Bool` and outputting `guess == bit` for `guess ← g bit` succeeds with
probability `(1 - succProbability (g false) + succProbability (g true)) / 2`. This is
`succProbability_uniform_bool_xor` with the complementary output convention. -/
theorem succProbability_uniform_bool_beq (g : Bool → Game) :
    (succProbability
      ((PMF.uniformOfFintype Bool).bind fun bit => (g bit).map (fun guess => guess == bit)) : ℝ) =
      (1 - (succProbability (g false) : ℝ) + succProbability (g true)) / 2 := by
  have hmap :
      ((PMF.uniformOfFintype Bool).bind fun bit => (g bit).map (fun guess => guess == bit)) =
        ((PMF.uniformOfFintype Bool).bind fun bit =>
          (g bit).map (fun guess => guess ^^ bit)).map Bool.not := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun bit => ?_)
    rw [PMF.map_comp]
    refine congrArg _ (funext fun guess => ?_)
    cases guess <;> cases bit <;> rfl
  rw [hmap, succProbability_not, failProbability_eq, NNReal.coe_sub (succProbability_le_one _),
    NNReal.coe_one, succProbability_uniform_bool_xor]
  ring

/-- The advantage between `g false` and `g true` is twice the guessing advantage of the game that
guesses a uniform hidden bit `bit` with the output of `g bit`. -/
theorem advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq (g : Bool → Game) :
    advantage (g false) (g true) =
      2 * guessingAdvantage
        ((PMF.uniformOfFintype Bool).bind fun bit => (g bit).map (fun guess => guess == bit)) := by
  have key : ∀ a b : ℝ, |a - b| = 2 * |(1 - a + b) / 2 - 1 / 2| := fun a b => by
    rw [show (1 - a + b) / 2 - 1 / 2 = (b - a) / 2 by ring, abs_div, Nat.abs_ofNat, abs_sub_comm]
    ring
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_ofNat, coe_guessingAdvantage, succProbability_uniform_bool_beq,
    coe_advantage]
  exact key _ _

/-- Guessing a uniform hidden bit with a guess drawn from `m`, independently of the bit, leaves
the outcome a fair coin. -/
theorem uniform_bool_bind_map_beq_const (m : PMF Bool) :
    ((PMF.uniformOfFintype Bool).bind fun bit => m.map (fun guess => guess == bit)) =
      PMF.uniformOfFintype Bool := by
  simp only [PMF.map, PMF.bind_comm (PMF.uniformOfFintype Bool) m]
  drop_uniform with guess
  relabel_uniform (fun bit => guess == bit)
  cases guess <;> decide

/-- Comparing certain acceptance with a fair coin gives advantage `2⁻¹`. -/
theorem advantage_pure_true_uniformBool :
    advantage (PMF.pure true) (Probability.PMF.uniformOfFintype Bool) = 2⁻¹ := by
  rw [advantage_pure_true_left]
  simp [failProbability, Probability.PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

/-- When two gated Boolean-indexed game families both abort (`PMF.pure false`) whenever
`P x = false`, pushing the uniform hidden-bit XOR inside the `P x = true` gate shifts both
acceptance probabilities by the same constant and therefore preserves `Game.advantage`. -/
theorem advantage_cond_uniform_bool_xor {α : Type*} (μ : PMF α) (P : α → Bool)
    (g₀ g₁ : α → Bool → Game) :
    advantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (μ.bind fun x => if P x then g₀ x b else PMF.pure false).map (· ^^ b))
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (μ.bind fun x => if P x then g₁ x b else PMF.pure false).map (· ^^ b)) =
    advantage
      (μ.bind fun x => if P x then (PMF.uniformOfFintype Bool).bind fun b => (g₀ x b).map (· ^^ b)
        else PMF.pure false)
      (μ.bind fun x => if P x then (PMF.uniformOfFintype Bool).bind fun b => (g₁ x b).map (· ^^ b)
        else PMF.pure false) := by
  let c : ENNReal := ∑' x : α, if P x then 0 else μ x * (2 : ENNReal)⁻¹
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top <|
    (tsum_le_tsum fun x => by
      split_ifs
      · exact bot_le
      · exact mul_le_of_le_one_right bot_le (by norm_num)).trans_eq μ.tsum_coe
  have hshift (F : α → Bool → Game) :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (μ.bind fun x => if P x then F x b else PMF.pure false).map (· ^^ b)) true =
      (μ.bind fun x => if P x then (PMF.uniformOfFintype Bool).bind fun b => (F x b).map (· ^^ b)
        else PMF.pure false) true + c := by
    have hcomm :
        ((PMF.uniformOfFintype Bool).bind fun b =>
          (μ.bind fun x => if P x then F x b else PMF.pure false).map (· ^^ b)) =
        μ.bind fun x => if P x then (PMF.uniformOfFintype Bool).bind fun b => (F x b).map (· ^^ b)
          else PMF.uniformOfFintype Bool := by
      simp only [PMF.map_bind]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind μ) (funext fun x => by cases P x <;> simp [PMF.map, PMF.bind_pure])
    rw [hcomm, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    exact tsum_congr fun x => by
      cases P x <;> simp [Probability.PMF.uniformOfFintype_apply, PMF.pure_apply]
  apply NNReal.eq
  rw [coe_advantage, coe_advantage]
  simp only [succProbability, ENNReal.coe_toNNReal_eq_toReal, hshift g₀, hshift g₁,
    ENNReal.toReal_add (PMF.apply_ne_top _ true) hc, add_sub_add_right_eq_sub]

end Game

namespace Experiment

/-- The bit-guessing form of the experiments `e false` and `e true`: draw a uniform hidden bit
`b`, run `e b` and return whether its output equals `b`. -/
noncomputable def guessBit (e : Bool → Experiment) : Experiment := do
  let b ← ProbComp.uniform Bool
  (· == b) <$> e b

theorem eval_guessBit (e : Bool → Experiment) :
    ProbComp.eval (guessBit e) =
      (PMF.uniformOfFintype Bool).bind fun b => (ProbComp.eval (e b)).map (· == b) := by
  simp only [guessBit, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map]

/-- The advantage between `e false` and `e true` is twice the guessing advantage of their
bit-guessing form. -/
theorem advantage_eq_two_mul_guessingAdvantage_guessBit (e : Bool → Experiment) :
    advantage (e false) (e true) = 2 * Game.guessingAdvantage (ProbComp.eval (guessBit e)) := by
  rw [eval_guessBit]
  exact Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq fun b => ProbComp.eval (e b)

end Experiment

end Cslib.Crypto
