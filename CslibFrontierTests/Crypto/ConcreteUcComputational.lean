/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.RealizePPT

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
(`ConcreteWitness.of_dummy_ppt` → `of_pptBudget_runtime` / `toWitness_pptBudget`), a concrete
`< 1` `ROCommitment` runtime bound check, and a positive/negative separation witness comparing
adversary-budgeted `ConcreteProfile.ofFullRuntime` / `toWitness_fullRuntime` /
`toEmulatesOn_fullRuntime` against environment-only `ConcreteProfile.ofRuntime` on an
unconditional query-bounded secret-guessing protocol over `Profile.all` with bounded-reply control
port `unitPort`.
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

/-! ### Positive and negative separation witnesses for `ofFullRuntime` vs `ofRuntime` -/

private def crackedNetPort : WordPort (RoutedNetQ 1 Unit (List Bool)) (RoutedNetR Bool Unit) :=
  WordPort.sum unitPartyPort ⟨encBits, Decoder.bits, encUnit, Decoder.unit⟩

private noncomputable def crackedProto : Protocol 1 Unit Bool (List Bool) Unit := fun κ C =>
  if C = ∅ then
    { State := List Bool × Bool
      init := (fun s => (s, false)) <$> BitString.sampleList κ
      handle
        | .inl _ => fun (s, c) => pure (some c, (s, c))
        | .inr g => fun (s, c) => pure ((), (s, c || decide (g = s))) }
  else
    { State := Unit
      init := pure ()
      handle
        | .inl _ => fun () => pure (some false, ())
        | .inr _ => fun () => pure ((), ()) }

private def silentCrackedProto : Protocol 1 Unit Bool (List Bool) Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun () => pure (some false, ())
      | .inr _ => fun () => pure ((), ()) }

private theorem length_crackedNet_reply_le
    (q : (Fin 1 × Unit) ⊕ RoutedNetQ 1 Unit (List Bool))
    (r : execSpec 1 Unit Bool (RoutedNetQ 1 Unit (List Bool)) (RoutedNetR Bool Unit) q) :
    ((WordInterface.exec unitPartyPort crackedNetPort).reply q r).length ≤ 3 := by
  rcases q with _ | _
  · change (unitPartyPort.reply r).length ≤ 3
    rcases r with _ | _ | _ <;> decide
  · change (crackedNetPort.reply r).length ≤ 3
    match r with
    | .inl none => decide
    | .inl (some false) => decide
    | .inl (some true) => decide
    | .inr () => decide

private theorem closeTo_cracked_runFrom (κ : ℕ) :
    ∀ {N : ℕ}
      (prog : ProbOracleComp
        (execSpec 1 Unit Bool (RoutedNetQ 1 Unit (List Bool)) (RoutedNetR Bool Unit)) Bool),
      ProbOracleComp.IsQueryBounded prog N →
      CloseTo
        ((BitString.uniformList κ).bind fun s =>
          (Machine.closeEval
            ((corruptRouter ∅ (crackedProto κ ∅)).runFrom prog (s, false))).map Prod.fst)
        ((Machine.closeEval
          ((corruptRouter ∅ (silentCrackedProto κ ∅)).runFrom prog ())).map Prod.fst)
        ((N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) := by
  intro N prog hN
  induction prog using OracleComp.induction generalizing N with
  | pure b =>
    uc_norm
    dsimp only
    rw [PMF.bind_const]
    exact (CloseTo.refl _).mono (zero_le : (0 : ℝ≥0∞) ≤ _)
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hN ⊢
    obtain ⟨hle, hcontN⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hN
    rcases q with k | q₀
    · rw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (ProbComp.unifFin k) from rfl]
      uc_norm
      rw [PMF.bind_comm]
      exact (CloseTo.bind (CloseTo.refl _) fun a _ => ih a (hcontN a)).mono
        (by simp only [Sum.elim_inl, Nat.sub_zero, zero_add, le_rfl])
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, (Nat.sub_add_cancel hle).symm⟩
      rw [show OracleComp.query (Sum.inr q₀) = ProbOracleComp.query q₀ from rfl]
      uc_norm
      rcases q₀ with ⟨i, ⟨⟩⟩ | (⟨i, ⟨⟩⟩ | g)
      · have hstep : ∀ s, Machine.closeEval (((corruptRouter ∅ (crackedProto κ ∅)).handle
            (.inl (i, ()))).run (s, false)) = PMF.pure (some false, (s, false)) := fun s => by
          rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]
          rfl
        have hstepS : Machine.closeEval (((corruptRouter ∅ (silentCrackedProto κ ∅)).handle
            (.inl (i, ()))).run ()) = PMF.pure (some false, ()) := by
          rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]
          rfl
        uc_norm! [hstep, hstepS]
        exact (ih (some false) (by simpa using hcontN (some false))).mono
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N')) (zero_le : (0 : ℝ≥0∞) ≤ _))
      · uc_norm! [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
        exact (ih (.inl none) (by simpa using hcontN (.inl none))).mono
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N')) (zero_le : (0 : ℝ≥0∞) ≤ _))
      · have hL : ∀ s, Machine.closeEval (((corruptRouter ∅ (crackedProto κ ∅)).handle
            (.inr (.inr g))).run (s, false)) = PMF.pure (.inr (), (s, decide (g = s))) :=
          fun s => by
            rw [corruptRouter_handle_inr_inr]
            rfl
        have hR : Machine.closeEval (((corruptRouter ∅ (silentCrackedProto κ ∅)).handle
            (.inr (.inr g))).run ()) = PMF.pure (.inr (), ()) := by
          rw [corruptRouter_handle_inr_inr]
          rfl
        uc_norm! [hL, hR]
        have hbad : CloseTo
            ((BitString.uniformList κ).bind fun s =>
              (Machine.closeEval ((corruptRouter ∅ (crackedProto κ ∅)).runFrom
                (cont (.inr ())) (s, decide (g = s)))).map Prod.fst)
            ((BitString.uniformList κ).bind fun s =>
              (Machine.closeEval ((corruptRouter ∅ (crackedProto κ ∅)).runFrom
                (cont (.inr ())) (s, false))).map Prod.fst)
            ((2 : ℝ≥0∞)⁻¹ ^ κ) :=
          closeTo_bind_uniformList_singleton g (add_zero _).le fun s _ hne => by
            rw [decide_eq_false (Ne.symm hne)]
            exact CloseTo.refl _
        refine (hbad.trans (ih (.inr ()) (by simpa using hcontN (.inr ())))).mono ?_
        push_cast
        rw [add_mul, one_mul, add_comm]

private theorem concreteWitness_crackedProto_fullRuntime
    {A : ExecAdversary 1 Unit Bool (List Bool) Unit Unit Unit}
    (hA : (Profile.all crackedNetPort).Eligible UCSharpnessInternal.unitPort A) :
    let p := ConcreteProfile.ofFullRuntime unitPartyPort UCSharpnessInternal.unitPort
      (Profile.all crackedNetPort) (fun _ => 3)
    ConcreteWitness p p crackedProto silentCrackedProto A A (fun _ b => b)
      (fun κ b => ((b.env.steps * (b.adv.steps + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
  intro p
  refine ⟨hA, fun _ _ _ _ _ ht => ht, fun κ b C Z draw ht => ?_⟩
  obtain ⟨_, hcapB, ⟨hE, _, haux⟩, hAdv⟩ := ht
  by_cases hC : C = ∅
  · subst hC
    rw [← Game.closeTo_iff_advantage_le, sampled, sampled]
    refine (CloseTo.bind (CloseTo.refl _) fun z hz => ?_).mono (by rw [zero_add])
    obtain ⟨Z_abs, hQ, hEq⟩ := exists_queryBounded_exec_of_withinFullRuntime
      hE hAdv hcapB z (haux z hz)
    rw [hEq crackedProto (fun _ => True) (fun _ _ => trivial)
        (fun q _ _ x _ => ⟨length_crackedNet_reply_le q x.1, trivial⟩)
        (fun _ _ _ _ _ _ => Nat.zero_le _),
      hEq silentCrackedProto (fun _ => True) (fun _ _ => trivial)
        (fun q _ _ x _ => ⟨length_crackedNet_reply_le q x.1, trivial⟩)
        (fun _ _ _ _ _ _ => Nat.zero_le _),
      Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    have hinit : (corruptRouter ∅ (crackedProto κ ∅)).init.eval =
        (BitString.uniformList κ).map
          (fun s => ((s, false) : (corruptRouter ∅ (crackedProto κ ∅)).State)) := by
      change ((fun s => (s, false)) <$> BitString.sampleList κ).eval = _
      rw [ProbComp.eval_map, BitString.eval_sampleList]
    have hinitS : (corruptRouter ∅ (silentCrackedProto κ ∅)).init.eval = PMF.pure () := rfl
    uc_norm! [hinit, hinitS]
    refine (closeTo_cracked_runFrom κ Z_abs hQ).mono (le_of_eq ?_)
    rw [ENNReal.coe_div (pow_ne_zero κ two_ne_zero), div_eq_mul_inv]
    push_cast
    rw [ENNReal.inv_pow]
  · have hEqProto : crackedProto κ C = silentCrackedProto κ C := by
      simp only [crackedProto, silentCrackedProto, hC, ↓reduceIte]
    have hrun : ∀ z, (exec crackedProto A C Z κ z).eval =
        (exec silentCrackedProto A C Z κ z).eval := fun z => by
      simp only [exec, execMachine, hEqProto]
    simp only [sampled, hrun, Game.advantage_self, zero_le]

/-- Positive witness: `WithinAdvControlTime` rejects zero control states, `crackedProto` satisfies
`ConcreteEmulates` on adversary-budgeted `ConcreteProfile.ofFullRuntime` (with bounded-reply
control port `unitPort`) with `< 1` concrete error, and `ConcreteEmulates.toEmulatesOn_fullRuntime`
recovers asymptotic `EmulatesOn` over `Profile.all`. -/
example :
    (∀ A : ExecAdversary 1 Unit Bool (List Bool) Unit Unit Unit,
      ¬ WithinAdvControlTime crackedNetPort UCSharpnessInternal.unitPort 0 3 4 4 ⟨1, 0, 10⟩ A) ∧
    (((4 * (3 + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 10 < 1) ∧
    ConcreteEmulates
      (ConcreteProfile.ofFullRuntime unitPartyPort UCSharpnessInternal.unitPort
        (Profile.all crackedNetPort) (fun _ => 3))
      (ConcreteProfile.ofFullRuntime unitPartyPort UCSharpnessInternal.unitPort
        (Profile.all crackedNetPort) (fun _ => 3))
      crackedProto silentCrackedProto (fun _ b => b)
      (fun κ b => ((b.env.steps * (b.adv.steps + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) ∧
    EmulatesOn unitPartyPort UCSharpnessInternal.unitPort
      (Profile.all crackedNetPort) (Profile.all crackedNetPort)
      crackedProto silentCrackedProto := by
  refine ⟨fun _ => not_withinAdvControlTime_zero_states, by norm_num,
    fun A hA => ⟨A, concreteWitness_crackedProto_fullRuntime hA⟩,
    ConcreteEmulates.toEmulatesOn_fullRuntime (.const 3)
      (fun A hA => ⟨A, concreteWitness_crackedProto_fullRuntime hA⟩) fun b hb => ?_⟩
  exact (hb.runtime_poly.env_poly.steps_poly.mul
    (hb.adv_poly.steps_poly.add (.const 1))).negligible_div_two_pow

private def queryAll :
    List (List Bool) →
      ProbOracleComp (netSpec (RoutedNetQ 1 Unit (List Bool)) (RoutedNetR Bool Unit)) Unit
  | [] => pure ()
  | g :: gs => do
    let _ ← ProbOracleComp.query (.inr g)
    queryAll gs

private theorem queriesSatisfy_queryAll :
    ∀ gs : List (List Bool),
      OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) (queryAll gs)
  | [] => OracleComp.QueriesSatisfy.pure _
  | _ :: gs => OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.query (by trivial)) fun _ => queriesSatisfy_queryAll gs

private theorem closeEval_runFrom_crackedProto_queryAll (κ : ℕ) :
    ∀ (gs : List (List Bool)) (s : List Bool) (c : Bool),
      Machine.closeEval
        ((corruptRouter ∅ (crackedProto κ ∅)).runFrom (liftNet (queryAll gs)) (s, c)) =
      PMF.pure ((), (s, c || decide (s ∈ gs)))
  | [], s, c => by
    uc_norm [queryAll, liftNet, List.not_mem_nil, decide_false, Bool.or_false]
  | g :: gs, s, c => by
    have hstep : Machine.closeEval (((corruptRouter ∅ (crackedProto κ ∅)).handle
        (.inr (.inr g))).run (s, c)) = PMF.pure (.inr (), (s, c || decide (g = s))) := by
      rw [corruptRouter_handle_inr_inr]
      rfl
    have hbool : ((c || decide (g = s)) || decide (s ∈ gs)) = (c || decide (s ∈ g :: gs)) := by
      cases c <;> by_cases h1 : g = s <;> by_cases h2 : s ∈ gs <;> simp [h1, h2, eq_comm]
    uc_norm! [queryAll, liftNet, hstep]
    rw [closeEval_runFrom_crackedProto_queryAll κ gs s (c || decide (g = s)), hbool]

private def bruteAdv (κ₀ : ℕ) : ExecAdversary 1 Unit Bool (List Bool) Unit Unit Unit :=
  fun κ _ =>
    { State := Unit
      init := pure ()
      handle := fun () () =>
        if κ = κ₀ then (fun _ => ((), ())) <$> queryAll (BitString.enumList κ₀) else pure ((), ()) }

private theorem isPPT_bruteAdv (κ₀ : ℕ) :
    (bruteAdv κ₀).IsPPT crackedNetPort UCSharpnessInternal.unitPort := by
  let encCall := encHandlerCall (encPPTParam 1)
    (encFinite (WordInterface.net UCSharpnessInternal.unitPort).Channel) encBits
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
    handle := ?_
    normalize := ComputableInPolyTime.const ([] : List Bool)
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ res hres => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact Nat.le_refl 0
  }⟩
  have hcond : ComputableInPolyTime
      (fun x : PPTParam 1 × ((WordInterface.net UCSharpnessInternal.unitPort).Channel × List Bool) ×
          List Bool => decide (x.1.secParam = κ₀)) encCall encBool := by
    have hsec : ComputableInPolyTime
        (fun x : PPTParam 1 ×
            ((WordInterface.net UCSharpnessInternal.unitPort).Channel × List Bool) × List Bool =>
          x.1.secParam) encCall encUnary := by
      polytime [encCall, encHandlerCall]
    exact ComputableInPolyTime.decide_eq' hsec (ComputableInPolyTime.const κ₀)
  have hprog : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True))
      ((fun _ => (UCSharpnessInternal.unitPort.reply (), encUnit ())) <$>
        queryAll (BitString.enumList κ₀)) :=
    (OracleComp.queriesSatisfy_map_iff _ _).mpr (queriesSatisfy_queryAll (BitString.enumList κ₀))
  have hyes : IsOraclePPTOn (Operation := Unit) encCall (encProd encBits encBits)
      (fun x => ProbOracleComp.lowerWith (WordInterface.net crackedNetPort) x.1.replyBound
        ((fun _ => (UCSharpnessInternal.unitPort.reply (), encUnit ())) <$>
          queryAll (BitString.enumList κ₀))) :=
    (crackedNetPort.isOraclePPTOn_lowerWith_of_fairCoins (out := encProd encBits encBits) _
      hprog).preprocess (by polytime [encCall, encHandlerCall])
  have hno : IsOraclePPTOn (Operation := Unit) encCall (encProd encBits encBits)
      (fun x => ProbOracleComp.lowerWith (WordInterface.net crackedNetPort) x.1.replyBound
        (pure (UCSharpnessInternal.unitPort.reply (), encUnit ()))) :=
    (crackedNetPort.isOraclePPTOn_lowerWith_of_fairCoins (out := encProd encBits encBits)
      (pure (UCSharpnessInternal.unitPort.reply (), encUnit ()))
      (OracleComp.QueriesSatisfy.pure _)).preprocess (by polytime [encCall, encHandlerCall])
  refine (IsOraclePPTOn.ite hcond hyes hno).congr fun x _ _ _ => ?_
  rcases x with ⟨⟨κ, rc, C⟩, ⟨⟨⟩, w⟩, st⟩
  by_cases hκ : κ = κ₀
  · simp only [wordHandle, bruteAdv, hκ, ↓reduceIte, StateT.run, map_eq_bind_pure_comp,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, Function.comp_def, bind_assoc,
      pure_bind]
    rfl
  · simp only [wordHandle, bruteAdv, hκ, ↓reduceIte, StateT.run, map_eq_bind_pure_comp,
      ProbOracleComp.lowerWith_pure, Function.comp_def, pure_bind]
    rfl

/-- Direct positive witness exercising `ConcreteWitness.toWitness_fullRuntime` on the concrete
strict-PPT adversary `bruteAdv 0`. -/
example :
    Witness unitPartyPort UCSharpnessInternal.unitPort
      (Profile.all crackedNetPort) (Profile.all crackedNetPort)
      crackedProto silentCrackedProto (bruteAdv 0) (bruteAdv 0) :=
  (concreteWitness_crackedProto_fullRuntime ⟨isPPT_bruteAdv 0, trivial⟩).toWitness_fullRuntime
    (isPPT_bruteAdv 0) (.const 3) fun _ hb =>
      (hb.runtime_poly.env_poly.steps_poly.mul
        (hb.adv_poly.steps_poly.add (.const 1))).negligible_div_two_pow

private theorem isPPT_probeSimEnv :
    probeSimEnv.IsPPT unitPartyPort UCSharpnessInternal.unitPort := by
  let iface := WordInterface.exec unitPartyPort UCSharpnessInternal.unitPort
  have h1 := iface.isOraclePPTOn_lowerWith_query
    (input := encEnvParam)
    (query := fun _ : EnvParam => (Sum.inr () : (Fin 1 × Unit) ⊕ Unit))
    (limit := fun e : EnvParam => e.replyBound)
    (by
      change ComputableInPolyTime (fun _ : EnvParam => (Sum.inr () : iface.Channel))
        encEnvParam (encFinite iface.Channel)
      realize_ppt)
    (by
      change ComputableInPolyTime (fun _ : EnvParam => encUnit ()) encEnvParam encBits
      realize_ppt)
    (by realize_ppt)
  have h2 := iface.isOraclePPTOn_lowerWith_query
    (input := encProd encEnvParam encBits)
    (query := fun _ : EnvParam × List Bool =>
      (Sum.inl ((0 : Fin 1), ()) : (Fin 1 × Unit) ⊕ Unit))
    (limit := fun p : EnvParam × List Bool => p.1.replyBound)
    (by
      change ComputableInPolyTime
        (fun _ : EnvParam × List Bool => (Sum.inl () : iface.Channel))
        (encProd encEnvParam encBits) (encFinite iface.Channel)
      realize_ppt)
    (by
      change ComputableInPolyTime
        (fun _ : EnvParam × List Bool => encProd (encFinEnum (Fin 1)) encUnit ((0 : Fin 1), ()))
        (encProd encEnvParam encBits) encBits
      realize_ppt)
    (by polytime)
  have hdec : ComputableInPolyTime
      (fun w : List Bool => decide (unitPartyPort.replyDecoder.decode w = some true))
      encBits encBool :=
    ComputableInPolyTime.decide_eq' unitPartyPort.replyDecoder.computableInPolyTime
      (ComputableInPolyTime.const (some true))
  refine ((IsOraclePPTOn.bind_with (second := fun e _ =>
      iface.reply ((.inl ((0 : Fin 1), ()) : (Fin 1 × Unit) ⊕ Unit)) <$>
        ProbOracleComp.lowerWith iface e.replyBound
          (ProbOracleComp.query ((.inl ((0 : Fin 1), ()) : (Fin 1 × Unit) ⊕ Unit))))
      h1 h2).map hdec).congr fun e _ _ _ => ?_
  have hdecEq : ∀ x,
      unitPartyPort.replyDecoder.decode (iface.reply (.inl ((0 : Fin 1), ())) x) = x :=
    unitPartyPort.replyDecoder.decode_enc
  simp only [probeSimEnv, queryAdv, queryParty, map_eq_bind_pure_comp,
    ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, bind_assoc, pure_bind,
    Function.comp_def, hdecEq]
  rfl

private theorem exec_crackedProto_bruteAdv (κ₀ : ℕ) (z : List Bool) :
    (exec crackedProto (bruteAdv κ₀) ∅ probeSimEnv κ₀ z).eval = PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : (execMachine crackedProto (bruteAdv κ₀) κ₀ ∅).init.eval =
      (BitString.uniformList κ₀).map
        (fun s => (((), (s, false)) : (execMachine crackedProto (bruteAdv κ₀) κ₀ ∅).State)) := by
    change ((fun s => (s, false)) <$> BitString.sampleList κ₀ >>= fun sP =>
      pure () >>= fun sA => pure (sA, sP)).eval = _
    simp only [bind_map_left, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    rfl
  uc_norm! [hinit]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans
    (PMF.bind_const _ _)
  have hmem : s ∈ BitString.enumList κ₀ :=
    BitString.mem_enumList.mpr (BitString.length_of_mem_support_uniformList hs)
  let s₀ : (execMachine crackedProto (bruteAdv κ₀) κ₀ ∅).State := ((), (s, false))
  let s₁ : (execMachine crackedProto (bruteAdv κ₀) κ₀ ∅).State := ((), (s, true))
  have h1 : Machine.closeEval (((execMachine crackedProto (bruteAdv κ₀) κ₀ ∅).handle
      (.inr ())).run s₀) = PMF.pure ((), s₁) := by
    rw [execMachine_handle_inr, Machine.closeEval_map]
    have hstep : ((bruteAdv κ₀ κ₀ ∅).handle ()).run s₀.1 =
        (fun _ => ((), ())) <$> queryAll (BitString.enumList κ₀) := by
      simp only [s₀, bruteAdv, StateT.run, ↓reduceIte]
    rw [hstep]
    uc_norm! [liftNet, s₀, s₁, closeEval_runFrom_crackedProto_queryAll, hmem]
  have h2 : Machine.closeEval (((execMachine crackedProto (bruteAdv κ₀) κ₀ ∅).handle
      (.inl (0, ()))).run s₁) = PMF.pure (some true, s₁) := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), Machine.closeEval_map]
    have hstep : ((crackedProto κ₀ ∅).handle (.inl (0, ()))).run s₁.2 =
        pure (some true, s₁.2) := rfl
    uc_norm! [hstep]
  dsimp only [s₀, s₁] at h1 h2
  uc_norm! [probeSimEnv, queryAdv, queryParty, h1, h2]

private theorem exec_silentCrackedProto_probeSimEnv
    (S : ExecAdversary 1 Unit Bool (List Bool) Unit Unit Unit) (κ₀ : ℕ) (z : List Bool) :
    (exec silentCrackedProto S ∅ probeSimEnv κ₀ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun st _ => ?_).trans
    (PMF.bind_const _ _)
  uc_norm [probeSimEnv, queryAdv, queryParty]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st'⟩ _ => ?_).trans
    (PMF.bind_const _ _)
  have h2 : Machine.closeEval (((execMachine silentCrackedProto S κ₀ ∅).handle
      (.inl (0, ()))).run st') = PMF.pure (some false, st') := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), Machine.closeEval_map]
    rcases st' with ⟨sA', ⟨⟩⟩
    uc_norm [silentCrackedProto, StateT.run]
  uc_norm! [h2]

/-- Negative witness: over environment-only `ConcreteProfile.ofRuntime` on `Profile.all`, the same
unconditionally secure `crackedProto` vs `silentCrackedProto` pair cannot satisfy
`ConcreteEmulates` with any polynomial-budget-negligible `ε`, even though `EmulatesOn` holds and
`ConcreteEmulates` holds on adversary-budgeted `ConcreteProfile.ofFullRuntime`. -/
example (minCap minCap' : ℕ → ℕ) (hcap : PolynomiallyBounded minCap)
    (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0)
    (hneg : ∀ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    ¬ ConcreteEmulates
      (ConcreteProfile.ofRuntime unitPartyPort UCSharpnessInternal.unitPort
        (Profile.all crackedNetPort) minCap)
      (ConcreteProfile.ofRuntime unitPartyPort UCSharpnessInternal.unitPort
        (Profile.all crackedNetPort) minCap')
      crackedProto silentCrackedProto Φ ε := by
  intro hCE
  have hdraw : IsPPTOn encUnary encBits emptySampler :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨budget, hpoly, hcapLe, hrun⟩ :=
    exists_polyRuntimeSchedule isPPT_probeSimEnv hdraw minCap hcap
  have ht : Filter.Tendsto (fun κ => ε κ (budget κ)) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hneg budget hpoly 0
  obtain ⟨κ₀, hlt⟩ := (ht.eventually_lt_const zero_lt_one).exists
  obtain ⟨S, _, _, hbound⟩ := hCE (bruteAdv κ₀) ⟨isPPT_bruteAdv κ₀, trivial⟩
  have hle := hbound κ₀ (budget κ₀) ∅ probeSimEnv emptySampler ⟨trivial, hcapLe κ₀, hrun κ₀⟩
  have hL : sampled (exec crackedProto (bruteAdv κ₀) ∅ probeSimEnv) emptySampler κ₀ =
      PMF.pure true := by
    simp only [sampled, emptySampler, ProbComp.eval_pure, PMF.pure_bind, exec_crackedProto_bruteAdv]
  have hR : sampled (exec silentCrackedProto S ∅ probeSimEnv) emptySampler κ₀ = PMF.pure false := by
    simp only [sampled, emptySampler, ProbComp.eval_pure, PMF.pure_bind,
      exec_silentCrackedProto_probeSimEnv]
  rw [hL, hR, Game.advantage_comm, Game.advantage_pure_false_left, Game.succProbability,
    PMF.pure_apply_self] at hle
  exact not_lt_of_ge (by simpa only [ENNReal.toNNReal_one] using hle) hlt

end ConcreteUcComputationalTests
