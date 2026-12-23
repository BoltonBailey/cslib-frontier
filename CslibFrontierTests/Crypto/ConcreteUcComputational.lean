/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Probabilistic.Sampling

set_option linter.privateModule false

/-!
# Concrete UC tests (`ComputationalConcrete`, `ConcreteSecurity`, `RuntimeConcrete`, `PPT/Concrete`)

Exercises concrete `WithinAuxLen` budgets on `BitString.sampleList`, empty-word `sampled`
collapse on a head-sensitive concrete run, length-monotone `CloseTo` and concrete-to-asymptotic
lifts (`Close`, `Witness`, `EmulatesOn`) on a concrete dyadic coin run and `silentCoinProto`,
parameterized `< 1` sharpness bounds from `exists_sampled_exec_sharpness`,
`exists_runtime_concreteWitness_sharpness`, and `exists_ppt_concreteWitness_sharpness` (including
`¬ ConcreteEmulates` and `¬ EmulatesOn` refutations), finite-control zero-state rejection for
`WithinRuntime`, concrete `PPT/Concrete.lean` dummy-adversary lifting
(`ConcreteWitness.of_dummy_ppt` → `of_pptBudget_runtime` / `toWitness_pptBudget`), and a concrete
`< 1` `ROCommitment` runtime bound check.
-/

namespace ConcreteUcComputationalTests

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Crypto.Protocols.UC.Computational.UCSharpnessInternal
open Turing.MultiTapeTM
open scoped ENNReal NNReal

private noncomputable def falseRun : Run := fun _ _ => pure false

private noncomputable def headBoolRun : Run := fun _ z => pure (decide (z.length > 0))

private noncomputable def emptySampler : Sampler := fun _ => pure []

private noncomputable def auxCoinRun : Run := fun k z =>
  if z = [] then pure false
  else (fun x => decide (x < 1)) <$> ProbComp.sampleBinaryNat k

private theorem closeTo_falseRun_auxCoinRun (k : ℕ) (z : List Bool) :
    CloseTo (falseRun k z).eval (auxCoinRun k z).eval
      ((((z.length : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞)) := by
  rw [Game.closeTo_iff_advantage_le]
  by_cases hz : z = []
  · simp [falseRun, auxCoinRun, hz]
  · have hpos_len : (1 : ℝ≥0) ≤ z.length := by
      exact_mod_cast Nat.pos_of_ne_zero (List.length_pos_iff.mpr hz).ne'
    have hpow_ne : NeZero (2 ^ k) := ⟨(Nat.pow_pos (by decide : 0 < 2)).ne'⟩
    have htrue :
        ProbComp.eval ((fun x => decide (x < 1)) <$> ProbComp.sampleBinaryNat k) true =
          ((1 : ℝ≥0∞) / (2 ^ k : ℕ)) := by
      rw [ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp]
      simp [Function.comp_def]
    have hadv :
        Game.advantage (falseRun k z).eval (auxCoinRun k z).eval =
          (1 : ℝ≥0) / (2 : ℝ≥0) ^ k := by
      simp only [falseRun, auxCoinRun, hz, ↓reduceIte, ProbComp.eval_pure,
        Game.advantage_pure_false_left, Game.succProbability, htrue]
      have hdiv :
          (1 : ℝ≥0∞) / (2 ^ k : ℕ) = (((1 : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (pow_ne_zero k two_ne_zero)]
        push_cast
        rfl
      rw [hdiv, ENNReal.toNNReal_coe]
    rw [hadv]
    exact div_le_div_of_nonneg_right hpos_len (pow_nonneg two_pos.le k)

example (k : ℕ) : WithinAuxLen k k BitString.sampleList := fun _ hz =>
  (BitString.length_of_mem_support_uniformList
    (by simpa only [BitString.eval_sampleList] using hz)).le

example : ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧ ∀ k, WithinAuxLen k (L k) BitString.sampleList :=
  withinAuxLen_of_isPPTOn isPPTOn_sampleList

example (k : ℕ) : sampled headBoolRun emptySampler k = PMF.pure false := by
  have h0 : WithinAuxLen k 0 emptySampler := fun z hz => by
    simp only [emptySampler, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    simp [hz]
  rw [sampled_eq_eval_empty_of_withinAuxLen_zero headBoolRun h0]
  simp [headBoolRun]

example :
    Game.IndistinguishableWithin (sampled falseRun) (sampled auxCoinRun)
      WithinAuxLen (fun k len => (len : ℝ≥0) / (2 : ℝ≥0) ^ k) :=
  indistinguishableWithin_sampled_of_closeTo fun k _ _ hw z hz =>
    (closeTo_falseRun_auxCoinRun k z).mono
      (ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hw z hz))
        (pow_nonneg (zero_le : (0 : ℝ≥0) ≤ 2) k)))

example :
    Game.IndistinguishableWithin (sampled falseRun) (sampled auxCoinRun)
      WithinAuxLen (fun k len => (len : ℝ≥0) / (2 : ℝ≥0) ^ k) :=
  indistinguishableWithin_sampled_auxLen_of_closeTo
    (fun k _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
      (pow_nonneg (zero_le : (0 : ℝ≥0) ≤ 2) k))
    closeTo_falseRun_auxCoinRun

example : Close falseRun auxCoinRun :=
  Close.of_indistinguishableWithin_auxLen
    (ε := fun k len => (len : ℝ≥0) / (2 : ℝ≥0) ^ k)
    (indistinguishableWithin_sampled_auxLen_of_closeTo
      (fun k _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
        (pow_nonneg (zero_le : (0 : ℝ≥0) ≤ 2) k))
      closeTo_falseRun_auxCoinRun)
    (fun _ hL => hL.negligible_div_two_pow)

example :
    Witness bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
      silentCoinProto silentCoinProto
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) :=
  Witness.of_indistinguishableWithin_auxLen
    (ε := fun _ _ _ _ => (0 : ℝ≥0))
    (by simpa using Adversary.isPPT_dummyAdversary 1 bitNetPort)
    (fun _ _ hz => hz)
    (fun _ _ _ => indistinguishableWithin_sampled_auxLen_of_closeTo
      (fun _ _ _ _ => le_rfl) fun _ _ => CloseTo.refl _)
    (fun _ _ _ _ _ => negligible_zero)

example :
    EmulatesOn bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
      silentCoinProto silentCoinProto :=
  EmulatesOn.of_indistinguishableWithin_auxLen
    (ε := fun _ _ _ _ _ => (0 : ℝ≥0))
    (fun A hA => ⟨A, hA, fun _ _ hz => hz, fun _ _ _ =>
      indistinguishableWithin_sampled_auxLen_of_closeTo
        (fun _ _ _ _ => le_rfl) fun _ _ => CloseTo.refl _⟩)
    (fun _ _ _ _ _ _ _ => negligible_zero)

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (1 : ℝ≥0) / 4) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (1 : ℝ≥0) / 4)) ∧
      ¬ Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ _ => (1 : ℝ≥0) / 5) ∧
      ¬ Close (exec X A C Z) (exec Y A C Z) := by
  obtain ⟨X, Y, A, C, Z, _, hconc, draw, hppt, _, _, hadv, _, hnot, hnotClose⟩ :=
    exists_sampled_exec_sharpness 2 1 (by decide) (by decide)
  have hquarter : ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 : ℝ≥0) / 4 := by norm_num
  have hlt : ((1 : ℝ≥0) / 5) < ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 := by norm_num
  refine ⟨X, Y, A, C, Z, ?_, ⟨draw, hppt, fun k => (hadv k).trans hquarter⟩,
    hnot (fun _ _ => (1 : ℝ≥0) / 5) ⟨0, hlt⟩, hnotClose⟩
  simpa only [hquarter] using hconc

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (C : Finset (Fin 1))
      (Z : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ len => if len = 0 then 0 else (3 : ℝ≥0) / 8) ∧
      (∃ draw : Sampler, IsPPTOn encUnary encBits draw ∧
        (∀ k, Game.advantage (sampled (exec X A C Z) draw k)
          (sampled (exec Y A C Z) draw k) = (3 : ℝ≥0) / 8)) ∧
      ¬ Game.IndistinguishableWithin (sampled (exec X A C Z)) (sampled (exec Y A C Z))
        WithinAuxLen (fun _ _ => (1 : ℝ≥0) / 3) ∧
      ¬ Close (exec X A C Z) (exec Y A C Z) := by
  obtain ⟨X, Y, A, C, Z, _, hconc, draw, hppt, _, _, hadv, _, hnot, hnotClose⟩ :=
    exists_sampled_exec_sharpness 3 3 (by decide) (by decide)
  have heigth : ((3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 3 = (3 : ℝ≥0) / 8 := by norm_num
  have hlt : ((1 : ℝ≥0) / 3) < ((3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 3 := by norm_num
  refine ⟨X, Y, A, C, Z, ?_, ⟨draw, hppt, fun k => (hadv k).trans heigth⟩,
    hnot (fun _ _ => (1 : ℝ≥0) / 3) ⟨0, hlt⟩, hnotClose⟩
  simpa only [heigth] using hconc

/-! ### Concrete runtime sharpness, zero-state rejection, and `< 1` `ROCommitment` regime check -/

example :
    ¬ WithinRuntime bitPartyPort bitNetPort 0 ⟨⟨1, 0, 10⟩, ⟨1, 1, 10⟩, 3, 1⟩
      headTriggerEnv BitString.sampleList ∧
    ¬ WithinRuntime bitPartyPort bitNetPort 0 ⟨⟨1, 1, 10⟩, ⟨1, 0, 10⟩, 3, 1⟩
      headTriggerEnv BitString.sampleList :=
  ⟨fun h => not_withinEnvControlTime_zero_states h.1,
    fun h => not_withinSamplerControlTime_zero_states h.2.1⟩

example :
    let A := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
    let p := ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort) (fun _ => 3)
    let draw : Sampler := fun κ => pure (true :: List.replicate κ true)
    ∃ budget : ℕ → RuntimeBudget,
      headTriggerEnv.IsPPT bitPartyPort bitNetPort ∧
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 3 ≤ (budget κ).replyCap) ∧
      (∀ κ, κ + 1 ≤ (budget κ).auxLen) ∧
      (∀ κ, WithinRuntime bitPartyPort bitNetPort κ (budget κ) headTriggerEnv draw) ∧
      ConcreteWitness p p silentCoinProto (latchedDyadicCoinProto 2 1) A A (fun _ r => r)
        (fun _ _ => (1 : ℝ≥0) / 4) ∧
      ((1 : ℝ≥0) / 4 < 1) ∧
      (∀ S κ, Game.advantage (sampled (exec silentCoinProto A ∅ headTriggerEnv) draw κ)
        (sampled (exec (latchedDyadicCoinProto 2 1) S ∅ headTriggerEnv) draw κ) =
          (1 : ℝ≥0) / 4) ∧
      (∀ S κ, Game.advantage
        (exec silentCoinProto A ∅ headTriggerEnv κ (false :: List.replicate κ true)).eval
        (exec (latchedDyadicCoinProto 2 1) S ∅ headTriggerEnv κ
          (false :: List.replicate κ true)).eval = 0) ∧
      (∀ Φ, ¬ ConcreteEmulates p p silentCoinProto (latchedDyadicCoinProto 2 1) Φ
        (fun _ _ => (1 : ℝ≥0) / 5)) ∧
      ¬ EmulatesOn bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
        silentCoinProto (latchedDyadicCoinProto 2 1) ∧
      (∃ b : ℕ, 1 < 2 ^ b ∧
        ((budget 0).env.steps : ℝ≥0) * ((1 : ℝ≥0) / (2 : ℝ≥0) ^ b) < 1 ∧
        ConcreteWitness p p silentCoinProto (latchedDyadicCoinProto b 1) A A (fun _ r => r)
          (fun _ _ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        ∀ Φ, ¬ ConcreteEmulates p p silentCoinProto (latchedDyadicCoinProto b 1) Φ
          (fun _ _ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ (b + 1))) := by
  obtain ⟨budget, hZ, hdraw, hpoly, hcap, haux, hrun, hsharp⟩ :=
    exists_runtime_concreteWitness_sharpness
  obtain ⟨hW, _, hadv, hzero, _, hnotCE, _, hnotE⟩ := hsharp 2 1 (by decide) (by decide)
  have hquarter : ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 : ℝ≥0) / 4 := by norm_num
  have hlt : ((1 : ℝ≥0) / 5) < ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 := by norm_num
  let b : ℕ := (budget 0).env.steps + 1
  have hltb : 1 < 2 ^ b := by
    have h1 : 1 < 2 ^ 1 := by decide
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hWb, _, _, _, _, hnotCEb, _, _⟩ := hsharp b 1 (by decide) hltb
  refine ⟨budget, hZ, hdraw, hpoly, hcap, haux, hrun, by simpa only [hquarter] using hW,
    by norm_num, fun S κ => (hadv S κ).trans hquarter, hzero,
    fun Φ => hnotCE Φ (fun _ _ => (1 : ℝ≥0) / 5) ⟨0, hlt⟩, hnotE, b, hltb, ?_,
    by simpa only [Nat.cast_one] using hWb, fun Φ => hnotCEb Φ _ ⟨0, ?_⟩⟩
  · have hstep_lt : (budget 0).env.steps < 2 ^ b :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt (Nat.lt_two_pow_self))
    have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos _
    rw [mul_one_div, div_lt_one hpow]
    exact_mod_cast hstep_lt
  · have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos _
    have hpow_lt : (2 : ℝ≥0) ^ b < (2 : ℝ≥0) ^ (b + 1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right hpow one_lt_two
    rw [Nat.cast_one, one_div, one_div]
    exact inv_strictAnti₀ hpow hpow_lt

example :
    roCommitConcreteDummyError id id 10 (2 * 4) < 1 ∧
    ConcreteWitness
      (roCommitRuntimeSource id id roCommitRealNetPort)
      (roCommitRuntimeTarget roCommitRealNetPort)
      (roCommitProtocol id id) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim id id)
      (fun _ b => b)
      (fun κ b => roCommitConcreteDummyError id id κ (2 * b.env.steps)) := by
  refine ⟨?_, roCommit_dummy_concreteWitness ⟨.id', .id'⟩⟩
  have hch : Nat.choose 8 2 = 28 := by decide
  simp only [roCommitConcreteDummyError, id_eq, hch]
  norm_num

example :
    ((ucAbsorbBound (ucAbsorbBound (2 * 1) 1) 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 6)) =
      (35 : ℝ≥0) / 64 ∧
    ((35 : ℝ≥0) / 64 < 1) ∧
    ∃ (Z : Environment 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
      (draw : Sampler) (budget : ℕ → RuntimeBudget),
      let dummy := dummyAdversary 1 (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      let p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
        (Profile.all compDummyNetPort) (fun _ => 5)
      ConcreteWitness p p
        (compose (orRepeatHybrid 2) (bernStepProto 6))
        (compose (orRepeatHybrid 2) falseStepProto)
        dummy (compSim (hybridSim dummySub) dummy) (fun _ b => b)
        (fun _ b =>
          ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) 1) 2 : ℝ≥0) *
            ((1 : ℝ≥0) / 2 ^ 6))) ∧
      (∀ κ, 5 ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime unitPartyPort compDummyNetPort κ (budget κ) Z draw) ∧
      (∀ (S : ExecAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) (κ : ℕ),
        Game.advantage
          (sampled (exec (compose (orRepeatHybrid 2) (bernStepProto 6)) dummy ∅ Z) draw κ)
          (sampled (exec (compose (orRepeatHybrid 2) falseStepProto) S ∅ Z) draw κ) =
          1 - (1 - (1 : ℝ≥0) / 2 ^ 6) ^ 2) ∧
      (0 < 1 - (1 - (1 : ℝ≥0) / 2 ^ 6) ^ 2 ∧ 1 - (1 - (1 : ℝ≥0) / 2 ^ 6) ^ 2 < 1) ∧
      (∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget),
        ¬ ConcreteEmulates p p
          (compose (orRepeatHybrid 2) (bernStepProto 6))
          (compose (orRepeatHybrid 2) falseStepProto) Φ (fun _ _ => (1 : ℝ≥0) / 64)) ∧
      ¬ EmulatesOn unitPartyPort compDummyNetPort
        (Profile.all compDummyNetPort) (Profile.all compDummyNetPort)
        (compose (orRepeatHybrid 2) (bernStepProto 6))
        (compose (orRepeatHybrid 2) falseStepProto) := by
  obtain ⟨hw, Z, draw, budget, _, _, _, hcap, hrun, hadv, hbounds, _, hnotCE, _, hnotE⟩ :=
    exists_compose_runtime_sharpness (k := 2) (L := 6) (by decide) (by decide)
  have hboundEq :
      ((ucAbsorbBound (ucAbsorbBound (2 * 1) 1) 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 6)) =
        (35 : ℝ≥0) / 64 := by
    norm_num [ucAbsorbBound]
  have hlt1 : (35 : ℝ≥0) / 64 < 1 := by norm_num
  have hbad : (1 : ℝ≥0) / 64 < 1 - (1 - (1 : ℝ≥0) / 2 ^ 6) ^ 2 := by
    rw [← NNReal.coe_lt_coe]
    have h1 : (1 : ℝ≥0) / 2 ^ 6 ≤ 1 := by exact_mod_cast (by norm_num : (1 : ℝ) / 2 ^ 6 ≤ 1)
    have h2 : (1 - (1 : ℝ≥0) / 2 ^ 6) ^ 2 ≤ 1 := pow_le_one₀ zero_le tsub_le_self
    rw [NNReal.coe_sub h2, NNReal.coe_pow, NNReal.coe_sub h1]
    norm_num
  refine ⟨hboundEq, hlt1, Z, draw, budget, hw, hcap, hrun, hadv, hbounds,
    fun Φ => hnotCE Φ (fun _ _ => (1 : ℝ≥0) / 64) ⟨0, hbad⟩, hnotE⟩

example :
    let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let pSub := ConcreteProfile.ofRuntime unitPartyPort unitNetPort
      (Profile.all unitNetPort) (fun _ => 3)
    let p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
      (Profile.all compDummyNetPort) (fun _ => 5)
    ∃ (ZSub : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      (Z : Environment 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
      (draw : Sampler) (budget : ℕ → RuntimeBudget) (L : ℕ),
      1 ≤ L ∧
      WithinRuntime unitPartyPort unitNetPort 0 (budget 0) ZSub draw ∧
      WithinRuntime unitPartyPort compDummyNetPort 0 (budget 0) Z draw ∧
      ConcreteWitness pSub pSub (bernStepProto L) falseStepProto dummySub dummySub
        (fun _ b => b) (fun _ b => (2 * b.env.steps : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      (2 * (budget 0).env.steps : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L) < 1 ∧
      (2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L) < 1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ 3 ∧
      1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ 3 < 1 ∧
      ∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
        ε 0 (budget 0) ≤ (2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L) →
        ¬ ConcreteEmulates p p
          (compose (orRepeatHybrid 3) (bernStepProto L))
          (compose (orRepeatHybrid 3) falseStepProto) Φ ε := by
  obtain ⟨ZSub, Z, draw, budget, _, _, _, _, _, hrunSub, hrunComp, hF⟩ :=
    exists_compose_runtime_factor_sharpness 3 (c := (2 : ℝ≥0)) (by norm_num)
  obtain ⟨L, hL1, hwSub, hSubLt, hgap, hCompLt, hnotF⟩ := hF 0
  exact ⟨ZSub, Z, draw, budget, L, hL1, hrunSub 0, hrunComp 0, hwSub, hSubLt, hgap, hCompLt, hnotF⟩

example :
    let dummy := dummyAdversary 1 (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
    let dummySub := dummyAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
    let pSub := ConcreteProfile.ofRuntime unitPartyPort unitNetPort
      (Profile.all unitNetPort) (fun _ => 3)
    let p := ConcreteProfile.ofRuntime unitPartyPort compDummyNetPort
      (Profile.all compDummyNetPort) (fun _ => 5)
    ∃ (ZSub : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      (Z : Environment 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
      (draw : Sampler) (budget : ℕ → RuntimeBudget) (k : ℕ),
      (if 2 * (budget 0).env.steps < k then (0 : ℝ≥0) else 1) = 0 ∧
      ConcreteWitness pSub pSub (thresholdProto k) falseCountProto dummySub dummySub
        (fun _ b => b) (fun _ b => if 2 * b.env.steps < k then 0 else 1) ∧
      Game.advantage
        (sampled (exec (thresholdProto k) dummySub ∅ ZSub) draw 0)
        (sampled (exec falseCountProto dummySub ∅ ZSub) draw 0) = 0 ∧
      (∀ (S : ExecAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))),
        Game.advantage
          (sampled (exec (compose (orRepeatHybrid k) (thresholdProto k)) dummy ∅ Z) draw 0)
          (sampled (exec (compose (orRepeatHybrid k) falseCountProto) S ∅ Z) draw 0) = 1) ∧
      ∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
        ε 0 (budget 0) < 1 →
        ¬ ConcreteEmulates p p
          (compose (orRepeatHybrid k) (thresholdProto k))
          (compose (orRepeatHybrid k) falseCountProto) Φ ε := by
  obtain ⟨ZSub, Z, draw, budget, _, _, _, _, hcap, hrunSub, _, hT⟩ :=
    exists_compose_runtime_threshold_sharpness
  let k : ℕ := 2 * (budget 0).env.steps + 1
  have hk : 2 * (budget 0).env.steps < k := Nat.lt_succ_self _
  obtain ⟨hwT, hadv, hnotT⟩ := hT 0 k hk
  have hzero : (if 2 * (budget 0).env.steps < k then (0 : ℝ≥0) else 1) = 0 := by simp [hk]
  have hsubAdv :
      Game.advantage
        (sampled (exec (thresholdProto k) (dummyAdversary 1 _ _) ∅ ZSub) draw 0)
        (sampled (exec falseCountProto (dummyAdversary 1 _ _) ∅ ZSub) draw 0) = 0 := by
    have hle := hwT.bound 0 (budget 0) ∅ ZSub draw
      ⟨trivial, (by decide : 3 ≤ 5).trans (hcap 0), hrunSub 0⟩
    rw [hzero] at hle
    exact le_antisymm hle zero_le
  exact ⟨ZSub, Z, draw, budget, k, hzero, hwT, hsubAdv, fun S => hadv S 0, hnotT⟩

example {tapes states replyCap auxLen : ℕ} {s : StageControlBudget}
    {Z : Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)}
    {draw : Sampler} :
    ¬ WithinRuntime unitPartyPort unitNetPort 0
      ⟨⟨tapes, states, 0⟩, s, replyCap, auxLen⟩ Z draw := by
  rintro ⟨⟨T, k, Control, _, M, _, _, hTle, hM⟩, _, _⟩
  have hT0 : T ⟨0, 0, []⟩ = 0 := Nat.eq_zero_of_le_zero (hTle 0 (Nat.zero_le _) [] (Nat.zero_le _))
  have hhalt := (hM ⟨0, 0, []⟩ Unit (fun _ u => PMF.pure ([], u)) ()).2
  rw [hT0] at hhalt
  have hmem : (M.initialConfig (encEnvParam ⟨0, 0, []⟩), ()) ∈
      (ProbOracleComp.runWith (fun _ (u : Unit) => PMF.pure ([], u))
        (M.runOracleConfigFrom 0 (M.initialConfig (encEnvParam ⟨0, 0, []⟩))) ()).support := by
    simp only [Turing.MultiTapePTM.runOracleConfigFrom, Turing.MultiTapePTM.runConfigFrom,
      Turing.MultiTapeMachine.runConfigFrom_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff]
  have hnone := hhalt _ hmem
  simp [Turing.MultiTapeMachine.initialConfig, Turing.Cfg.init] at hnone

example :
    EmulatesOn unitPartyPort compDummyNetPort
      ⟨compDummyNetPort,
        fun A => ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧ ∀ κ C, (A κ C).IsBounded (q κ),
        fun _ _ _ => True⟩
      ⟨compDummyNetPort,
        fun A => ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧ ∀ κ C, (A κ C).IsBounded (q κ),
        fun _ _ _ => True⟩
      (compose (orRepeatHybrid 2) (fun κ C => bernStepProto (κ + 2) κ C))
      (compose (orRepeatHybrid 2) falseStepProto) := by
  have hrc5 : ∀ r : RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit),
      (compDummyNetPort.reply r).length ≤ 5 := fun
    | .inl none => by decide
    | .inl (some false) => by decide
    | .inl (some true) => by decide
    | .inr (.inl ()) => by decide
    | .inr (.inr (.inl none)) => by decide
    | .inr (.inr (.inl (some false))) => by decide
    | .inr (.inr (.inl (some true))) => by decide
    | .inr (.inr (.inr ())) => by decide
  exact emulatesOn_orRepeat_bernStep_diag 2 compDummyNetPort hrc5

example :
    ∃ (X Y : Protocol 1 Bool Bool Unit Unit)
      (party : WordPort (Fin 1 × Bool) (Option Bool))
      (net : WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (A S : _) (c d cN dN : ℕ),
      let pPPT := ConcreteProfile.ofPPTBudget party net (Profile.all net) (fun _ => 3)
      let pRun := ConcreteProfile.ofRuntime party net (Profile.all net) (fun _ => 3)
      1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cN ∧ 1 ≤ dN ∧
      Adversary.IsPPT A net net ∧
      A ≠ dummyAdversary 1 _ _ ∧
      ConcreteWitness pPPT pPPT X Y A S (fun _ r => r)
        (fun κ r => (ControlTime.gluePoly c d (κ + r.queries + r.reqLen + 3) : ℝ≥0) *
          ((1 : ℝ≥0) / 4)) ∧
      ConcreteWitness pRun pRun X Y A S (fun _ r => r)
        (fun κ r =>
          (ControlTime.gluePoly c d
            (κ + r.env.steps + ControlTime.gluePoly cN dN
              (2 * Nat.card (WordInterface.exec party net).Channel +
                r.env.steps + 2) + 3) : ℝ≥0) *
            ((1 : ℝ≥0) / 4)) ∧
      ∃ (Z : _) (draw : _) (budgetPPT : ℕ → PPTEnvBudget) (budgetRun : ℕ → RuntimeBudget),
        Z.IsPPT party net ∧
        (∀ κ, WithinPPTEnv party net κ (budgetPPT κ) Z draw) ∧
        (∀ κ, WithinRuntime party net κ (budgetRun κ) Z draw) ∧
        (∀ S' κ, Game.advantage (sampled (exec X A ∅ Z) draw κ)
          (sampled (exec Y S' ∅ Z) draw κ) = (1 : ℝ≥0) / 4) ∧
        (∀ Φ, ¬ ConcreteEmulates pPPT pPPT X Y Φ (fun _ _ => (1 : ℝ≥0) / 5)) ∧
        (∀ Φ, ¬ ConcreteEmulates pRun pRun X Y Φ (fun _ _ => (1 : ℝ≥0) / 5)) ∧
        ¬ EmulatesOn party net (Profile.all net) (Profile.all net) X Y := by
  obtain ⟨X, Y, party, net, A, S, c, d, cN, dN, hc, hd, hcN, hdN, hA, hne,
    hWP, hWR, Z, draw, budgetPPT, budgetRun, hZ, _, _, _, hwithinPPT, _, _, hwithinRun,
    hadv, _, _, hnotCE_ppt, _, hnotCE_run, _, hnotE⟩ :=
    exists_ppt_concreteWitness_sharpness 2 1 (by decide) (by decide)
  have hquarter : ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 = (1 : ℝ≥0) / 4 := by norm_num
  have hlt : ((1 : ℝ≥0) / 5) < ((1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 2 := by norm_num
  refine ⟨X, Y, party, net, A, S, c, d, cN, dN, hc, hd, hcN, hdN, hA, hne,
    ?_, ?_, Z, draw, budgetPPT, budgetRun, hZ, hwithinPPT, hwithinRun,
    fun S' κ => (hadv S' κ).trans hquarter,
    fun Φ => hnotCE_ppt Φ (fun _ _ => (1 : ℝ≥0) / 5) ⟨0, hlt⟩,
    fun Φ => hnotCE_run Φ (fun _ _ => (1 : ℝ≥0) / 5) ⟨0, hlt⟩,
    hnotE⟩
  · simpa only [hquarter] using hWP
  · simpa only [hquarter] using hWR

example {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)}
    {net : WordPort (RoutedNetQ n I N₁) (RoutedNetR O R₁)} {adv : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {pDum : Profile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {tDum : ConcreteProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) PPTEnvBudget}
    {minCapDum : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {D : ExecAdversary n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁)}
    {A : ExecAdversary n I O N₁ R₁ Q R} {ε_D : ℕ → PPTEnvBudget → ℝ≥0}
    (hminDum : PolynomiallyBounded minCapDum)
    (child : ConcreteWitness (ConcreteProfile.ofPPTBudget party net pDum minCapDum) tDum
      X F (dummyAdversary n _ _) D (fun _ r => r) ε_D)
    (hA : A.IsPPT net adv)
    (hAR : Machine.IsReplyBounded A (WordInterface.net net) (WordInterface.net adv))
    (hsim : t.Eligible adv (compSim D A))
    (hpDum_asym : ∀ C Z, p.tester A C Z →
      pDum.tester (dummyAdversary n _ _) C (absorbAdversary C A Z))
    (ht_asym : ∀ C Z, p.tester A C Z → t.tester (compSim D A) C Z)
    (hneg : ∀ c d (budget : ℕ → PPTEnvBudget), PPTEnvBudget.IsPolynomial budget →
      Negligible fun κ => ε_D κ
        ⟨ControlTime.gluePoly c d (κ + (budget κ).queries + (budget κ).reqLen + minCapDum κ),
          ControlTime.gluePoly c d (κ + (budget κ).queries + (budget κ).reqLen + minCapDum κ),
          minCapDum κ, (budget κ).auxLen⟩) :
    ∃ (minCap : ℕ → ℕ) (c d cN dN : ℕ),
      PolynomiallyBounded minCap ∧
      Witness party adv p t X F A (compSim D A) ∧
      ConcreteWitness (ConcreteProfile.ofRuntime party adv p minCap)
        (ConcreteProfile.ofRuntime party adv t minCap) X F A (compSim D A) (fun _ r => r)
        fun κ r => ε_D κ
          ⟨ControlTime.gluePoly c d
              (κ + r.env.steps + ControlTime.gluePoly cN dN
                (2 * Nat.card (WordInterface.exec party adv).Channel + r.env.steps + 2) +
                minCapDum κ),
            ControlTime.gluePoly c d
              (κ + r.env.steps + ControlTime.gluePoly cN dN
                (2 * Nat.card (WordInterface.exec party adv).Channel + r.env.steps + 2) +
                minCapDum κ),
            minCapDum κ, r.auxLen⟩ := by
  obtain ⟨c, d, cR, dR, -, -, -, -, hlift⟩ :=
    ConcreteWitness.of_dummy_ppt child hA hAR hsim hpDum_asym ht_asym
  let minCap : ℕ → ℕ := fun κ =>
    ControlTime.gluePoly cR dR (2 * κ + 2 * minCapDum κ + Nat.card (Finset (Fin n)) + 2)
  have hpoly : PolynomiallyBounded minCap := by
    change PolynomiallyBounded fun κ =>
      cR * (2 * κ + 2 * minCapDum κ + Nat.card (Finset (Fin n)) + 2 + 1) ^ dR
    exact (PolynomiallyBounded.const cR).mul
      ((((((PolynomiallyBounded.const 2).mul .id).add
        ((PolynomiallyBounded.const 2).mul hminDum)).add
          (.const (Nat.card (Finset (Fin n))))).add (.const 3)).pow dR)
  have hW_ppt := hlift minCap minCap (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨cN, dN, -, -, hW_run⟩ := ConcreteWitness.of_pptBudget_runtime hW_ppt (fun _ => le_rfl)
  exact ⟨minCap, c, d, cN, dN, hpoly,
    ConcreteWitness.toWitness_pptBudget hpoly hW_ppt (hneg c d), hW_run⟩

end ConcreteUcComputationalTests
