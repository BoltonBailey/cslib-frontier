/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Oracle substitution for polynomial-time oracle classes

If an oracle language `O₁` belongs to `P^{O₂}`, a polynomial-time computation relative to `O₁`
becomes one relative to `O₂`: each query to `O₁` is answered by running the polynomial-time
`O₂`-oracle program deciding `O₁`. The simulation runs a finite oracle machine for the outer
computation and replaces each of its oracle steps by a call to the inner program; the outer clock
bounds both the number and the length of the queries, so the composite stays polynomial.

The special case where `O₁` many-one reduces to `O₂` is
`Cslib.Complexity.PolyTimeReducible.PWithOracle_subset` in
`CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone`, which also covers non-Boolean
outputs.

## Main results

* `Cslib.Complexity.computableInPolyTimeWithOracle_run_of_fuel`: simulating a finite oracle machine
  on a polynomial-time prepared input for a polynomial-time unary step count, answering queries
  with a polynomial-time oracle function.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_mem_PWithOracle`: a Boolean function
  computable in polynomial time relative to `O₁ ∈ P^{O₂}` is computable in polynomial time
  relative to `O₂`.
* `Cslib.Complexity.PWithOracle_subset_of_mem_PWithOracle`,
  `Cslib.Complexity.NPWithOracle_subset_of_mem_PWithOracle`: if `O₁ ∈ P^{O₂}`, then
  `P^{O₁} ⊆ P^{O₂}` and `NP^{O₁} ⊆ NP^{O₂}`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {encA : α ↪ List Bool}

/-- One simulated instruction of a finite oracle machine `machine` when each query to its oracle is
answered by running the deterministic oracle program `prog`. -/
private def oracleAnswerStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    WordQueryComp Unit (Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :=
  if (machine.pendingQuery cfg).isSome then
    (fun b => machine.receiveBit (cfg, b)) <$> prog (machine.pendingRequest cfg)
  else
    pure (machine.localStep cfg)

private theorem interpret_oracleAnswerStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret ProbOracleComp.query (oracleAnswerStep machine prog cfg) =
      if (machine.pendingQuery cfg).isSome then
        (fun b => machine.receiveBit (cfg, b)) <$>
          OracleComp.interpret ProbOracleComp.query (prog (machine.pendingRequest cfg))
      else
        pure (machine.localStep cfg) := by
  unfold oracleAnswerStep
  split <;> simp [OracleComp.interpret_map]

attribute [local fun_prop] Turing.MultiTapePTM.pendingQuery_pt
  Turing.MultiTapePTM.pendingRequest_pt Turing.MultiTapePTM.receiveBit_pt
  Turing.MultiTapePTM.localStep_pt

private theorem isOraclePPTOn_oracleAnswerStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool}
    (hprog : Probability.IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (prog w))) :
    Probability.IsOraclePPTOn encFiniteConfig encFiniteConfig
      (fun cfg =>
        OracleComp.interpret ProbOracleComp.query (oracleAnswerStep machine prog cfg)) := by
  simp only [interpret_oracleAnswerStep]
  realize_ppt

private theorem spaceBound_of_mem_support_oracleAnswerStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    {inputSize steps : ℕ}
    {cfg next : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit}
    (hcfg : Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps 1 cfg)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (oracleAnswerStep machine prog cfg))) :
    Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) 1 next := by
  rw [interpret_oracleAnswerStep] at hnext
  split_ifs at hnext with hq
  · obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    have hstep := machine.spaceBound_answerStep (fun _ => b) hcfg
    rw [machine.answerStep_bit (fun _ => b)] at hstep
    simpa [hq] using hstep
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    have hstep := machine.spaceBound_answerStep (fun _ => false) hcfg
    rw [machine.answerStep_bit (fun _ => false)] at hstep
    simpa [hq] using hstep

private theorem interpret_id_oracleAnswerStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool} {O : Set (List Bool)} {g : List Bool → Bool}
    (hg : ∀ w, OracleComp.interpret (m := Id) (languageOracle O) (prog w) = g w)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret (m := Id) (languageOracle O) (oracleAnswerStep machine prog cfg) =
      machine.answerStep (fun q => [g q.2]) cfg := by
  rw [machine.answerStep_bit]
  unfold oracleAnswerStep
  split_ifs with hq
  · rw [OracleComp.interpret_map, hg]
    rfl
  · rfl

/-- Interpret a finite oracle machine on a polynomial-time prepared input word `inputFn a` for a
polynomial-time unary step count `fuelFn a`, answering each query with a polynomial-time
`O`-oracle Boolean function `g`. The first bit of the output is the Boolean result. -/
theorem computableInPolyTimeWithOracle_run_of_fuel {O : Set (List Bool)}
    {g : List Bool → Bool} (hg : ComputableInPolyTimeWithOracle O g encBits encBool)
    {k m : ℕ} (machine : Turing.MultiTapePTM k Bool (Fin m) Unit)
    {inputFn : α → List Bool} (hinput : ComputableInPolyTime inputFn encA encBits)
    {fuelFn : α → ℕ} (hfuel : ComputableInPolyTime fuelFn encA encUnary) :
    ComputableInPolyTimeWithOracle O (fun a =>
      ((machine.answerStep (fun q => [g q.2]))^[fuelFn a]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (inputFn a))).tapes.output.headD
          false) encA encBool := by
  obtain ⟨prog, hprog, hg⟩ := hg.exists_bool_program
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hinit : ComputableInPolyTime
      (fun a => Turing.MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (inputFn a)) encA encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init hinput machine.initial
  have hinput_pb : PolyBounded (fun a => (encA a).length) (fun a => (inputFn a).length) :=
    hinput.polyBounded_length
  have hfuel_pb : PolyBounded (fun a => (encA a).length) fuelFn := by
    simpa only [encUnary_apply, List.length_replicate] using hfuel.polyBounded_length
  have hbound : PolyBounded (fun a => (encA a).length)
      (fun a => cf * ((inputFn a).length + fuelFn a + 1 + 1)) := by
    growth_poly
  have hit := (Probability.IsOraclePPTOn.iterate_spec hfuel hinit
    (isOraclePPTOn_oracleAnswerStep machine hprog.isOraclePPTOn)
    (fun a i cfg => Turing.MultiTapeMachine.FiniteConfig.SpaceBound (inputFn a).length i 1 cfg)
    (fun _ => Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
    (fun _ _ _ _ hinv _ hnext =>
      spaceBound_of_mem_support_oracleAnswerStep machine prog hinv hnext)
    hbound
    (fun _ _ _ hi hinv => (hcf _ _ _ _ hinv).trans (Nat.mul_le_mul_left cf (by omega)))).1
  refine .of_program (program := fun a => (fun cfg => cfg.tapes.output.headD false) <$>
    OracleComp.iterate (fuelFn a) (oracleAnswerStep machine prog)
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (inputFn a))) ?_ fun a => ?_
  · refine Probability.IsOraclePPTOn.isOraclePolyTimeOn ?_
    simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
    exact hit.map (by fun_prop)
  · rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
    simp only [interpret_id_oracleAnswerStep machine hg]
    rfl

/-- Interpret a finite machine with a polynomial clock, using a polynomial-time oracle
computation to supply its replies. The first bit of the output is the Boolean result. -/
private theorem computableInPolyTimeWithOracle_run {O : Set (List Bool)}
    {g : List Bool → Bool} (hg : ComputableInPolyTimeWithOracle O g encBits encBool)
    {k m : ℕ} (machine : Turing.MultiTapePTM k Bool (Fin m) Unit) (c d : ℕ) :
    ComputableInPolyTimeWithOracle O (fun a =>
      ((machine.answerStep (fun q => [g q.2]))^[c * ((encA a).length + 1) ^ d]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))).tapes.output.headD
          false) encA encBool :=
  computableInPolyTimeWithOracle_run_of_fuel (encA := encA) hg machine
    (ComputableInPolyTime.of_eq (encIn := encA) (encOut := encBits) fun _ => rfl) (by realize_ppt)

/-- A Boolean oracle program agrees with the first output bit of its clocked machine. -/
private theorem exists_clocked_bool_run {O : Set (List Bool)} {f : α → Bool}
    (hf : ComputableInPolyTimeWithOracle O f encA encBool) :
    ∃ (k m : ℕ) (machine : Turing.MultiTapePTM k Bool (Fin m) Unit) (c d : ℕ),
      ∀ a, ((machine.answerStep (languageOracle O))^[c * ((encA a).length + 1) ^ d]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))).tapes.output.headD
          false = f a := by
  obtain ⟨program, hcert, hprogram⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  refine ⟨k, m, machine, c, d, fun a => ?_⟩
  rw [← machine.interpret_run_pure_false, hrun a (languageOracle O), hprogram a]
  simp

open Classical in
/-- **Oracle substitution for polynomial-time Boolean computations**: if an oracle language `O₁`
belongs to `P^{O₂}` and `f : α → Bool` is computable in polynomial time relative to `O₁`, then
`f` is computable in polynomial time relative to `O₂`. -/
theorem ComputableInPolyTimeWithOracle.of_mem_PWithOracle {O₁ O₂ : Set (List Bool)} {f : α → Bool}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits)
    (hf : ComputableInPolyTimeWithOracle O₁ f encA encBool) :
    ComputableInPolyTimeWithOracle O₂ f encA encBool := by
  obtain ⟨g, hg, hgO₁⟩ := hO₁
  obtain rfl : g = fun w => decide (w ∈ O₁) := funext fun w =>
    Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((hgO₁ w).mpr h),
      fun h => (hgO₁ w).mp (of_decide_eq_true h)⟩
  obtain ⟨k, m, machine, c, d, hrun⟩ := exists_clocked_bool_run hf
  exact funext hrun ▸ computableInPolyTimeWithOracle_run (encA := encA) hg machine c d

open Classical in
/-- A polynomial-time Boolean oracle computation extends to all raw inputs by running its
machine under the same clock and reading the first output bit. -/
theorem ComputableInPolyTimeWithOracle.exists_bool_extension {O : Set (List Bool)}
    {f : α → Bool} (hf : ComputableInPolyTimeWithOracle O f encA encBool) :
    ∃ g : List Bool → Bool, ComputableInPolyTimeWithOracle O g encBits encBool ∧
      ∀ a, g (encA a) = f a := by
  obtain ⟨k, m, machine, c, d, hrun⟩ := exists_clocked_bool_run hf
  exact ⟨_, computableInPolyTimeWithOracle_run (encA := encBits)
    (computableInPolyTimeWithOracle_mem O) machine c d, hrun⟩

/-- If `O₁ ∈ P^{O₂}`, then `P^{O₁} ⊆ P^{O₂}`. -/
theorem PWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    PWithOracle O₁ enc ⊆ PWithOracle O₂ enc :=
  fun _ ⟨f, hf, hL⟩ => ⟨f, hf.of_mem_PWithOracle hO₁, hL⟩

/-- If `O₁ ∈ P^{O₂}`, then `NP^{O₁} ⊆ NP^{O₂}`. -/
theorem NPWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    NPWithOracle O₁ enc ⊆ NPWithOracle O₂ enc :=
  fun _ hL =>
    let ⟨p, V, hV, hL⟩ := mem_NPWithOracle.1 hL
    mem_NPWithOracle.2 ⟨p, V, hV.of_mem_PWithOracle hO₁, hL⟩

end Cslib.Complexity
