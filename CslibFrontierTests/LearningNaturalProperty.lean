/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.MachineLearning.UniformLearning.ComplexityDistinguisher
import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.NaturalProperty

/-!
# Tests: uniform learning distinguishers and natural-property non-vacuity

* `membershipOracle` pads short queries with `false` and truncates long queries.
* Satisfiability (`{false}`) and unsatisfiability (`Set.univ`) of `HasNontrivialLearner`.
* `projLearner` witnesses non-vacuity of `isNatural_PPoly_and_isUseful_SIZE_of_card_le_of_gap`
  on the nonempty class `SIZE projSize`.
-/

namespace CslibFrontierTests.LearningNaturalProperty

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.NaturalProof
  Cslib.MachineLearning.UniformLearning Cslib.Probability Turing.MultiTapeTM Filter
open scoped BigOperators

/-! ### Membership oracle padding/truncation and `HasNontrivialLearner` boundaries -/

example (f : BooleanFunction 2) :
    membershipOracle f ((), [true]) = pure [f ![true, false]] ∧
      membershipOracle f ((), [false, true, true]) = pure [f ![false, true]] := by
  have short : BitString.ofList 2 [true] = ![true, false] := by decide
  have long : BitString.ofList 2 [false, true, true] = ![false, true] := by decide
  exact ⟨congrArg (fun x => (pure [f x] : ProbComp (List Bool))) short,
    congrArg (fun x => (pure [f x] : ProbComp (List Bool))) long⟩

private def falseCircuit (n : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) (Op.const false) Fin.elim0

private theorem computableInPolyTime_word :
    ComputableInPolyTime (fun n => gatesOutputWord (falseCircuit n)) encUnary encBits := by
  have h : ComputableInPolyTime
      (fun n : ℕ => (([(Op.const false, [])] : List (Op × List ℕ)), n)) encUnary
      (encProd (encList encGate) encNat) :=
    (ComputableInPolyTime.const _).prod ComputableInPolyTime.unary_to_binary
  refine h.of_enc_eq fun n => ?_
  change encProd (encList encGate) encNat
    ((falseCircuit n).code.1, ((falseCircuit n).outputs 0).toNat) = _
  rw [falseCircuit, Circuit.code_oneGate]; rfl

theorem hasNontrivialLearner_false :
    HasNontrivialLearner fun n => {fun _ : BitString n => false} := by
  obtain ⟨t, s, ht, -, h⟩ := computableInPolyTime_word.exists_bounds
  refine ⟨2, fun n => t (encUnary n).length, fun m => ?_,
    HasOracleLearner.of_computesOracleInTimeOn h.computesOracleInTimeOn ?_⟩
  · have hpoly : PolynomiallyBounded fun n => t n * n ^ m := by fun_prop
    filter_upwards [hpoly.eventually_lt_two_pow] with n hn
    simpa only [encUnary_apply, List.length_replicate] using hn.le
  · filter_upwards [eventually_ge_atTop 2] with n hn f hf
    rw [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right]
    · exact bot_le
    refine not_not_intro ⟨falseCircuit n, rfl, ?_⟩
    have hvalue : (fun x => (falseCircuit n).eval interpretation x 0) = f := by
      rw [Set.mem_singleton_iff.1 hf]; rfl
    have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [hvalue, uniformError_self, sub_nonneg, div_le_div_iff₀ (by positivity) two_pos]
    linarith

/-- All Boolean functions have no non-trivial learner. -/
example : ¬HasNontrivialLearner fun _ => Set.univ := by
  intro h
  obtain ⟨D, -, hD⟩ := h.exists_isComplexityDistinguisher
  obtain ⟨n, hclass, haverage⟩ := hD.exists
  have : 𝔼 g : BooleanFunction n, (ProbComp.eval ((D n).run (membershipOracle g)) true).toReal ≤
      1 / 3 :=
    Finset.expect_le Finset.univ_nonempty fun g _ => hclass g (Set.mem_univ g)
  linarith

/-! ### Non-vacuity of `isNatural_PPoly_and_isUseful_SIZE_of_card_le_of_gap` -/

variable {n : ℕ}

private def basisVec (i : Fin n) : BitString n := fun j => decide (i = j)

private noncomputable def projLearner : QueryLearner (Fin n) Unit :=
  QueryLearner.ofNonadaptive (fun _ => List.ofFn basisVec)
    fun f _ x => decide (∃ i : Fin n, (f (basisVec i) && x i) = true)

private theorem projLearner_congr {f₁ f₂ : BooleanFunction n}
    (h : ∀ y ∈ List.ofFn basisVec, f₁ y = f₂ y) :
    (fun x : BitString n => decide (∃ i : Fin n, (f₁ (basisVec i) && x i) = true)) =
      fun x : BitString n => decide (∃ i : Fin n, (f₂ (basisVec i) && x i) = true) := by
  funext x
  have hmem : ∀ i : Fin n, f₁ (basisVec i) = f₂ (basisVec i) := fun i =>
    h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  simp only [hmem]

private theorem eval_projLearner (f : BooleanFunction n) :
    (projLearner ()).eval f = fun x => decide (∃ i : Fin n, (f (basisVec i) && x i) = true) :=
  QueryLearner.eval_ofNonadaptive (fun _ _ _ h => projLearner_congr h) f ()

private theorem hasCircuit_projLearner : (projLearner (n := n)).HasCircuit n (2 * n + 1) := by
  refine QueryLearner.hasCircuit_ofNonadaptive (fun _ _ _ h => projLearner_congr h) fun _ => ?_
  let F : BooleanFunction (n + n) := fun y =>
    decide (∃ i : Fin n, (y (Fin.castAdd n i) && y (Fin.natAdd n i)) = true)
  obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := inputs (n + n))
    (Finset.univ : Finset (Fin n))
    (fun i (y : BitString (n + n)) => y (Fin.castAdd n i) && y (Fin.natAdd n i))
    (c := 1) (m := n) (by simp) fun i _ =>
      (Synthesis.of_mem (s := inputs (n + n)) ⟨Fin.castAdd n i, rfl⟩).and
        (Synthesis.of_mem (s := inputs (n + n)) ⟨Fin.natAdd n i, rfl⟩)
  have hFg : F = g := funext fun y => Bool.eq_iff_iff.2 <| by
    simp only [F, decide_eq_true_iff, hg, Finset.mem_univ, true_and]
  refine ⟨basisVec, F, ?_, fun f x => ?_⟩
  · simpa only [hFg, Nat.mul_comm] using hsyn.complexity_le
  · simp only [F, Fin.append_left, Fin.append_right]

private theorem learns_projLearner_zero :
    (projLearner (n := n)).Learns (Cslib.Probability.PMF.uniformOfFintype Unit)
      {f | complexity interpretation (single f) ≤ 0} 0 0 := by
  rw [QueryLearner.learns_iff]
  intro f hf
  change complexity interpretation (single f) ≤ 0 at hf
  have hex : ∃ i : Fin n, f = fun x => x i := by
    by_contra h
    push Not at h
    have := one_le_complexity_single (I := interpretation) h
    omega
  obtain ⟨i, rfl⟩ := hex
  have heval : (projLearner ()).eval (fun x => x i) = fun x => x i := by
    rw [eval_projLearner]
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      simp only [Bool.and_eq_true, basisVec, decide_eq_true_iff] at hj
      exact hj.1 ▸ hj.2
    · intro hx
      exact ⟨i, by simp [basisVec, hx]⟩
  simp [heval]

private def projSize : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

example :
    Language.ofSlices (fun | 0 => fun _ => false | _ + 1 => fun x => x 0) ∈ SIZE projSize ∧
    IsNatural PPoly (fun n => (projLearner (n := n)).lowAgreement ((1 - 0) * (1 - 0))) ∧
    IsUseful (SIZE projSize)
      fun n => (projLearner (n := n)).lowAgreement ((1 - 0) * (1 - 0)) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | n)
    · simp only [Language.slice_ofSlices, projSize]
      exact (Synthesis.const false).complexity_le
    · simp only [Language.slice_ofSlices, projSize, complexity_single_proj, le_rfl]
  · refine isNatural_PPoly_and_isUseful_SIZE_of_card_le_of_gap
      (q := fun n => n) (t := fun n => 2 * n + 1 + 7) (c := 3)
      (fun n => ?_) (fun n => ?_) (fun n => hasCircuit_projLearner.hasCircuitTests) ?_
      (fun _ => ⟨le_rfl, zero_le_one⟩) ?_
    · simp only [Fintype.card_unit]; exact Nat.one_le_two_pow
    · have hn : n < 2 ^ n := Nat.lt_two_pow_self
      have hpow : 2 ^ n * 8 ≤ 2 ^ (3 * (n + 1)) := by
        rw [show 8 = 2 ^ 3 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)
      omega
    · filter_upwards [eventually_ge_atTop 1] with n hn
      cases n with
      | zero => omega
      | succ k => exact learns_projLearner_zero
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h4n : (4 * n : ℝ) ≤ 2 ^ (n + 1) := by
        have hnat : 4 * n ≤ 2 ^ (n + 1) := by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
              have hk4 : 4 ≤ 2 ^ (k + 1) := le_trans (by norm_num)
                (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ k + 1))
              rw [pow_succ]; omega
        exact_mod_cast hnat
      have hq : (n : ℝ) / 2 ^ (n + 1) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hpow : (4 : ℝ) ≤ 2 ^ (3 * n) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (3 * n) := pow_le_pow_right₀ one_le_two (by omega)
      have hinv : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      norm_num; linarith

end CslibFrontierTests.LearningNaturalProperty
