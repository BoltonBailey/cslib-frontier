/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.Basic
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Time-Space RAM and VMW Simulation Concrete Witnesses

Consolidated concrete channel-op well-formedness, quantum RAM execution, and VMW density-matrix
simulation tests.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.TimeSpace.Quantum.Basic

open Cslib.Quantum Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM

example : ChannelOp.WellFormed 1 (.not 0) := by decide
example : ChannelOp.WellFormed 2 (.cnot 0 1) := by decide
example : ¬ ChannelOp.WellFormed 2 (.cnot 1 1) := by decide
example : ¬ ChannelOp.WellFormed 1 (.hadamard 1) := by decide

example : ChannelOp.acceptProb 1 [] = 0 := ChannelOp.acceptProb_one_nil
example : ChannelOp.acceptProb 1 [.not 0] = 1 := ChannelOp.acceptProb_one_not

section BellPair

open Matrix

private def bits (a b : Bool) : Fin 2 → Bool := ![a, b]

private theorem bits_eq {a b c d : Bool} : bits a b = bits c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem gate_pure (g : GateCode) (ψ : Qubits 2) :
    RealChannelStep.applyDM 2 (.gate g) (pureState ψ) =
      pureState (Circuit.eval (Circuit.ofCodes 2 [g]) ψ) :=
  mul_pureState_mul_conjTranspose (Circuit.matrix (Circuit.ofCodes 2 [g])).val ψ

-- The full density matrix has mass on 00 and 11 with the off-diagonal coherence intact.
private theorem bell :
    ChannelOp.evalDM 2 [.hadamard 0, .cnot 0 1] =
      (1 / 2 : ℂ) • pureState (ket (bits true true) + ket (bits false false)) := by
  obtain ⟨H, hH⟩ : ∃ g, GateCode.toPlacedGate? 2 ⟨true, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr (by decide))
  obtain ⟨C, hC⟩ : ∃ g, GateCode.toPlacedGate? 2 ⟨false, 1, [0]⟩ = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr (by decide))
  let a : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hhalf : a * star a = 1 / 2 := by
    unfold a
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hFirst : H.eval (ket (inputState 2 [])) =
      a • (ket (bits true false) + ket (bits false false)) := by
    rw [GateCode.eval_toPlacedGate_hadamard_ket hH (by decide), Fintype.sum_bool]
    have hbit (b : Bool) : Function.update (inputState 2 []) 0 b = bits b false := by
      cases b <;> decide
    simp [hbit, a, show inputState 2 [] 0 = false by rfl, smul_add, add_comm]
  have hSecond (b : Bool) : C.eval (ket (bits b false)) = ket (bits b b) := by
    rw [GateCode.eval_toPlacedGate_ket hC (by decide)]
    apply congrArg ket
    cases b <;> decide
  simp only [ChannelOp.evalDM, RealChannelStep.evalDM, List.map_cons, List.map_nil,
    ChannelOp.toRealChannelStep, RealChannelStep.runDM_cons, RealChannelStep.runDM_nil,
    gate_pure, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hH, hC,
    Circuit.eval_cons, Circuit.eval_nil, hFirst, map_smul, map_add, hSecond]
  rw [pureState_smul, hhalf]

private theorem projectSecond (b x y : Bool) :
    projBitMat 2 1 b *ᵥ (ket (bits x y)).ofLp =
      if y = b then (ket (bits x y)).ofLp else 0 := by
  funext z
  rw [projBitMat, Matrix.mulVec_diagonal]
  by_cases hz : z = bits x y
  · subst z
    cases b <;> cases y <;> simp [bits]
  · simp [hz, ite_apply]

private theorem flipSecond :
    flipBitMat 2 1 *ᵥ (ket (bits true true)).ofLp = (ket (bits true false)).ofLp := by
  funext z
  have hflip : Function.update (bits true true) 1 false = bits true false := by decide
  simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (if z = Function.update (bits true true) 1 false then (1 : ℂ) else 0) = _
  rw [hflip]

-- Measuring the second bit keeps the correlated populations and removes both cross terms.
private theorem measured :
    ChannelOp.evalDM 2 [.hadamard 0, .cnot 0 1, .measure 1] =
      (1 / 2 : ℂ) • pureState (ket (bits false false)) +
      (1 / 2 : ℂ) • pureState (ket (bits true true)) := by
  change RealChannelStep.applyDM 2 (.measure 1)
    (ChannelOp.evalDM 2 [.hadamard 0, .cnot 0 1]) = _
  rw [bell]
  simp only [RealChannelStep.applyDM, Matrix.mul_smul, Matrix.smul_mul,
    mul_pureState_mul_conjTranspose, WithLp.ofLp_add, Matrix.mulVec_add, projectSecond,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero, WithLp.toLp_ofLp]

-- Resetting the second bit moves the 11 population to 10 while the 00 population stays put.
private theorem reset :
    ChannelOp.evalDM 2 [.hadamard 0, .cnot 0 1, .measure 1, .reset 1] =
      (1 / 2 : ℂ) • pureState (ket (bits false false)) +
      (1 / 2 : ℂ) • pureState (ket (bits true false)) := by
  have hzero : pureState (0 : Qubits 2) = 0 := by
    apply Matrix.ext
    intro i j
    simp
  change RealChannelStep.applyDM 2 (.reset 1)
    (ChannelOp.evalDM 2 [.hadamard 0, .cnot 0 1, .measure 1]) = _
  rw [measured]
  simp only [RealChannelStep.applyDM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_pureState_mul_conjTranspose, ← Matrix.mulVec_mulVec, projectSecond,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.mulVec_zero, flipSecond,
    WithLp.toLp_zero, WithLp.toLp_ofLp, hzero, smul_zero, zero_add, add_zero]

private theorem acceptTwo (ops : List ChannelOp) :
    ChannelOp.acceptProb 2 ops =
      (ChannelOp.evalDM 2 ops (bits true false) (bits true false) +
       ChannelOp.evalDM 2 ops (bits true true) (bits true true)).re := by
  have h : onesAt 2 [0] = {bits true false, bits true true} := by decide
  have hne : bits true false ≠ bits true true := by decide
  simp only [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb,
    h, Finset.sum_pair hne, ChannelOp.evalDM]

example : ChannelOp.acceptProb 2 [.hadamard 0, .cnot 0 1] = 1 / 2 := by
  rw [acceptTwo, bell]
  norm_num [Matrix.smul_apply, smul_eq_mul, bits_eq, Complex.div_re, Complex.normSq_apply]

example : ChannelOp.acceptProb 2 [.hadamard 0, .cnot 0 1, .measure 1, .reset 1] = 1 / 2 := by
  rw [acceptTwo, reset]
  norm_num [Matrix.smul_apply, smul_eq_mul, bits_eq, Complex.div_re, Complex.normSq_apply]

end BellPair

example :
    let prog : QuantumProgram .additive 1 :=
      [.op (.const ⟨0, by decide⟩ 0), .qop (.not ⟨0, by decide⟩), .halt]
    QuantumExecInSpace 4 1 prog ∅ (.init []) [.not 0] 3 := by
  intro prog
  let s₀ : State 1 := .init []
  let d₁ : Data 1 := s₀.data.set ⟨0, by decide⟩ 0
  let s₁ : State 1 := ⟨1, d₁⟩
  let s₂ : State 1 := ⟨2, d₁⟩
  have h1 : QuantumStep 4 1 prog ∅ s₀ s₁ none :=
    QuantumStep.op rfl (by simp [Op.eval, Data.put_of_fits (fits_zero 4), d₁])
      (by simp [Op.probes, Probe.writes])
  have h2 : QuantumStep 4 1 prog ∅ s₁ s₂ (some (.not 0)) := by
    have hres : (QuantumRegOp.not ⟨0, by decide⟩).resolve d₁ = .not 0 := by
      simp [QuantumRegOp.resolve, d₁, Data.set]
    rw [← hres]
    exact QuantumStep.qop (w := 4) (q := 1) (p := prog) (W := ∅)
      (s := s₁) (qo := .not ⟨0, by decide⟩) rfl (by rw [hres]; decide)
  exact ⟨s₂, 2, (QuantumRunsInSpace.refl s₀).tail h1 |>.tail h2, rfl, rfl⟩

example : RandRunsInWriteSet 4 ([.halt ⟨0, by decide⟩] : Program .additive 1) ∅ 1
    (.running (.init [])) := by
  refine ⟨?_, fun cfg hmem => ?_⟩
  · simp [probes, State.init, Probe.writes]
  · trivial

example : palindromeLang ∈ PrTISP_RAM .additive encBits id (fun _ => 1) :=
  RAMTISP_subset_PrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const

example : palindromeLang ∈ BQTISP_RAM .additive encBits id (fun _ => 1) :=
  RAMTISP_subset_BQTISP_RAM palindrome_mem_RAMTISP_additive_linear_const

example : palindromeLang ∈ PrTISP_RAM .additive encBits (fun n => n + 1) (fun n => n + 1) :=
  PrTISP_RAM_mono (t₁ := id) (s₁ := fun _ => 1) (fun _ => Nat.le_succ _)
    (fun n => Nat.le_add_left 1 n)
    (RAMTISP_subset_PrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

example : palindromeLang ∈ BQTISP_RAM .additive encBits (fun n => n + 1) (fun n => n + 1) :=
  BQTISP_RAM_mono (t₁ := id) (s₁ := fun _ => 1) (fun _ => Nat.le_succ _)
    (fun n => Nat.le_add_left 1 n)
    (RAMTISP_subset_BQTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

end CslibFrontierTests.TimeSpace.Quantum.Basic

namespace Cslib.Complexity.Tests.VMWSimulation

open Cslib.Quantum Cslib.WordRAM Cslib.Complexity Matrix

/-- Identity bitstring encoding `List Bool ↪ List Bool`. -/
def idEnc : List Bool ↪ List Bool :=
  (Equiv.refl (List Bool)).toEmbedding

/-- Non-trivial language of binary strings whose first bit is `true`. -/
def firstBitLang : Set (List Bool) :=
  {x | x.getD 0 false = true}

example : [true] ∈ firstBitLang := rfl
example : [false] ∉ firstBitLang := by simp [firstBitLang]
example : ([] : List Bool) ∉ firstBitLang := by simp [firstBitLang]

private def b0 : Fin 1 → Bool := fun _ => false
private def b1 : Fin 1 → Bool := fun _ => true

private theorem eq_b0_or_b1 (y : Fin 1 → Bool) : y = b0 ∨ y = b1 := by
  cases h : y 0
  · left; funext j; rw [Fin.eq_zero j]; exact h
  · right; funext j; rw [Fin.eq_zero j]; exact h

private theorem b0_ne_b1 : b0 ≠ b1 := fun h => by
  have := congrFun h 0
  simp [b0, b1] at this

private theorem sum_fin1_bool {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ y : Fin 1 → Bool, f y = f b0 + f b1 := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_b0_or_b1 y
  rw [huniv, Finset.sum_pair b0_ne_b1]

private theorem applyDM_reset_one_qubit {ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ChannelOp.applyDM 1 (.reset 0) ρ = pureState (ket (inputState 1 [])) := by
  have htr : ρ b0 b0 + ρ b1 b1 = 1 := by
    have h := hρ.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, sum_fin1_bool] at h
    exact h
  have h0_eq : inputState 1 [] = b0 := by
    funext j; rw [Fin.eq_zero j]; rfl
  have h0v : b0 0 = false := rfl
  have h1v : b1 0 = true := rfl
  have hupd10 : Function.update b1 0 false = b0 := by
    funext j; rw [Fin.eq_zero j]; rfl
  ext y x
  simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, projBitMat, flipBitMat,
    diagonal_apply, Nat.zero_lt_one, ↓reduceDIte, of_apply, sum_fin1_bool, h0_eq, pureState_apply,
    ket_apply]
  rcases eq_b0_or_b1 y with rfl | rfl <;> rcases eq_b0_or_b1 x with rfl | rfl
  · simp [h0v, h1v, hupd10, b0_ne_b1, b0_ne_b1.symm, htr]
  · simp [h0v, h1v, hupd10, b0_ne_b1.symm]
  · simp [h0v, h1v, hupd10, b0_ne_b1.symm]
  · simp [h0v, h1v, hupd10, b0_ne_b1.symm]

/-- Concrete mid-circuit measurement + reset channel sequence (`acceptProb = 0`). -/
private def opsResetNo : List ChannelOp :=
  [.hadamard 0, .measure 0, .reset 0]

/-- Concrete mid-circuit measurement + reset + `not` channel sequence (`acceptProb = 1`). -/
private def opsResetYes : List ChannelOp :=
  [.hadamard 0, .measure 0, .reset 0, .not 0]

private theorem evalDM_opsResetNo :
    ChannelOp.evalDM 1 opsResetNo = pureState (ket (inputState 1 [])) := by
  have hwf : ∀ op ∈ ([.hadamard 0, .measure 0] : List ChannelOp), op.WellFormed 1 := by
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> decide
  have hdm : IsDensityMatrix (ChannelOp.evalDM 1 [.hadamard 0, .measure 0]) :=
    ChannelOp.isDensityMatrix_evalDM hwf
  have hsplit : opsResetNo = [.hadamard 0, .measure 0] ++ [.reset 0] := rfl
  rw [hsplit, ChannelOp.evalDM, RealChannelStep.evalDM, List.map_append,
    RealChannelStep.runDM_append]
  change ChannelOp.runDM 1 [.reset 0] (ChannelOp.evalDM 1 [.hadamard 0, .measure 0]) = _
  rw [ChannelOp.runDM_cons, ChannelOp.runDM_nil]
  exact applyDM_reset_one_qubit hdm

private theorem acceptProb_opsResetNo : ChannelOp.acceptProb 1 opsResetNo = 0 := by
  rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb]
  change (∑ y ∈ onesAt 1 [0], ChannelOp.evalDM 1 opsResetNo y y).re = 0
  rw [evalDM_opsResetNo]
  exact ChannelOp.acceptProb_one_nil

private theorem acceptProb_opsResetYes : ChannelOp.acceptProb 1 opsResetYes = 1 := by
  have hsplit : opsResetYes = opsResetNo ++ [.not 0] := rfl
  rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb,
    RealChannelStep.evalDM, hsplit, List.map_append, RealChannelStep.runDM_append]
  change (∑ y ∈ onesAt 1 [0],
    ChannelOp.runDM 1 [.not 0] (ChannelOp.evalDM 1 opsResetNo) y y).re = 1
  rw [evalDM_opsResetNo]
  exact ChannelOp.acceptProb_one_not

private theorem gateMat_H1 (y x : Fin 1 → Bool) :
    (Circuit.matrix (Circuit.ofCodes 1 [⟨true, 0, []⟩])).val y x =
      (if x 0 && y 0 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have hpg : GateCode.toPlacedGate? 1 ⟨true, 0, []⟩ =
      some ⟨1, Gate.hadamard, ⟨![⟨0, Nat.zero_lt_one⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [GateCode.toPlacedGate?]
  have hrun : Circuit.run (Circuit.ofCodes 1 [⟨true, 0, []⟩]) x =
      ∑ c : Bool, ((if x ⟨0, Nat.zero_lt_one⟩ && c then (-1 : ℂ) else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (Function.update x ⟨0, Nat.zero_lt_one⟩ c) := by
    simpa only [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
      Circuit.eval_cons, Circuit.eval_nil] using
      GateCode.eval_toPlacedGate_hadamard_ket hpg Nat.zero_lt_one x
  have heq := congrArg (fun v : Qubits 1 => v.ofLp y) hrun
  have hlhs : (Circuit.run (Circuit.ofCodes 1 [⟨true, 0, []⟩]) x).ofLp y =
      (Circuit.matrix (Circuit.ofCodes 1 [⟨true, 0, []⟩])).val y x := by
    simp only [Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlhs] at heq
  rw [heq]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  rw [Finset.sum_eq_single (y 0)]
  · have hy : Function.update x ⟨0, Nat.zero_lt_one⟩ (y 0) = y := by
      funext j; rw [Fin.eq_zero j]; simp
    rw [hy, ite_eq_left rfl, mul_one]
    rfl
  · intro c _ hne
    have hy : y ≠ Function.update x ⟨0, Nat.zero_lt_one⟩ c := fun h => by
      have := congrFun h 0; simp at this; exact hne this.symm
    rw [ite_eq_right hy, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem inv_sqrt_two_sq :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

private theorem evalDM_snoc (ops : List ChannelOp) (op : ChannelOp) :
    ChannelOp.evalDM 1 (ops ++ [op]) = op.applyDM 1 (ChannelOp.evalDM 1 ops) := by
  rw [ChannelOp.evalDM, RealChannelStep.evalDM, List.map_append, RealChannelStep.runDM_append]
  change ChannelOp.runDM 1 [op] (ChannelOp.evalDM 1 ops) = _
  rw [ChannelOp.runDM_cons, ChannelOp.runDM_nil]

/-- Direct density-matrix evaluation of `H` (`|+⟩⟨+|`, non-`{0,1}` acceptance probability `1/2`),
unitary interference `H; H` (`|0⟩⟨0|`, acceptance probability `0`), and mid-circuit dephasing
`H; measure; H` (maximally mixed state, acceptance probability `1/2`). -/
private theorem acceptProb_hadamard_interference :
    ChannelOp.acceptProb 1 [.hadamard 0] = 1 / 2 ∧
    ChannelOp.acceptProb 1 [.hadamard 0, .hadamard 0] = 0 ∧
    ChannelOp.acceptProb 1 [.hadamard 0, .measure 0, .hadamard 0] = 1 / 2 := by
  have h0_eq : inputState 1 [] = b0 := by funext j; rw [Fin.eq_zero j]; rfl
  have h0v : b0 0 = false := rfl
  have h1v : b1 0 = true := rfl
  have hH : ChannelOp.evalDM 1 [.hadamard 0] = Matrix.of fun _ _ => ((2 : ℂ)⁻¹) := by
    ext y x
    simp only [ChannelOp.evalDM, RealChannelStep.evalDM, List.map_cons, List.map_nil,
      RealChannelStep.runDM_cons, RealChannelStep.runDM_nil, ChannelOp.toRealChannelStep,
      RealChannelStep.applyDM, Matrix.mul_apply, conjTranspose_apply, sum_fin1_bool, h0_eq,
      pureState_apply, ket_apply, gateMat_H1, of_apply, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    rcases eq_b0_or_b1 y with rfl | rfl <;> rcases eq_b0_or_b1 x with rfl | rfl <;>
      · simp only [h0v, h1v, b0_ne_b1.symm, Bool.false_and, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, one_mul, mul_one, mul_zero, zero_mul, add_zero, map_one, map_zero]
        ring_nf
        rw [inv_sqrt_two_sq]
        norm_num
  have hHH : ChannelOp.evalDM 1 [.hadamard 0, .hadamard 0] = pureState (ket (inputState 1 [])) := by
    refine (evalDM_snoc [.hadamard 0] (.hadamard 0)).trans ?_
    rw [hH]
    ext y x
    simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
      Matrix.mul_apply, conjTranspose_apply, sum_fin1_bool, h0_eq, pureState_apply, ket_apply,
      gateMat_H1, of_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    rcases eq_b0_or_b1 y with rfl | rfl <;> rcases eq_b0_or_b1 x with rfl | rfl
    all_goals simp [h0v, h1v, b0_ne_b1.symm]
    ring_nf
    rw [← Complex.ofReal_inv, inv_sqrt_two_sq]
    norm_num
  have hHM : ChannelOp.evalDM 1 [.hadamard 0, .measure 0] =
      Matrix.diagonal (fun _ => ((2 : ℂ)⁻¹)) := by
    refine (evalDM_snoc [.hadamard 0] (.measure 0)).trans ?_
    rw [hH]
    ext y x
    simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
      Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, projBitMat, diagonal_apply,
      Nat.zero_lt_one, ↓reduceDIte, sum_fin1_bool, of_apply]
    rcases eq_b0_or_b1 y with rfl | rfl <;> rcases eq_b0_or_b1 x with rfl | rfl <;>
      simp [h0v, h1v, b0_ne_b1, b0_ne_b1.symm]
  have hHMH : ChannelOp.evalDM 1 [.hadamard 0, .measure 0, .hadamard 0] =
      Matrix.diagonal (fun _ => ((2 : ℂ)⁻¹)) := by
    refine (evalDM_snoc [.hadamard 0, .measure 0] (.hadamard 0)).trans ?_
    rw [hHM]
    ext y x
    simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
      Matrix.mul_apply, conjTranspose_apply, diagonal_apply, sum_fin1_bool, gateMat_H1,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    rcases eq_b0_or_b1 y with rfl | rfl <;> rcases eq_b0_or_b1 x with rfl | rfl
    all_goals simp [h0v, h1v, b0_ne_b1, b0_ne_b1.symm]
    all_goals ring_nf
    all_goals rw [← Complex.ofReal_inv, inv_sqrt_two_sq]
    all_goals norm_num
  have hones : onesAt 1 [0] = {b1} := by
    ext y
    simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
      forall_eq, Finset.mem_singleton]
    rcases eq_b0_or_b1 y with rfl | rfl <;> simp [h0v, h1v, b0_ne_b1]
  refine ⟨?_, ?_, ?_⟩
  · rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb]
    change (∑ y ∈ onesAt 1 [0], ChannelOp.evalDM 1 [.hadamard 0] y y).re = 1 / 2
    rw [hH, hones, Finset.sum_singleton]
    simp [one_div]
  · rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb]
    change (∑ y ∈ onesAt 1 [0], ChannelOp.evalDM 1 [.hadamard 0, .hadamard 0] y y).re = 0
    rw [hHH]
    exact ChannelOp.acceptProb_one_nil
  · rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb]
    change (∑ y ∈ onesAt 1 [0], ChannelOp.evalDM 1 [.hadamard 0, .measure 0, .hadamard 0] y y).re =
      1 / 2
    rw [hHMH, hones, Finset.sum_singleton]
    simp [one_div]

/-- Instantiating `vmwAcceptProb_eq` on `H; H` (destructive interference, `acceptProb = 0`) vs.
`H; measure; H` (mid-circuit dephasing, `acceptProb = 1/2`). -/
example :
    ((vmwAcceptPMF 1 [.hadamard 0, .hadamard 0]) true).toReal = 15 / 32 ∧
    ((vmwAcceptPMF 1 [.hadamard 0, .measure 0, .hadamard 0]) true).toReal = 1 / 2 := by
  have hwf1 : ∀ op ∈ ([.hadamard 0, .hadamard 0] : List ChannelOp), op.WellFormed 1 := by
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> decide
  have hwf2 : ∀ op ∈ ([.hadamard 0, .measure 0, .hadamard 0] : List ChannelOp),
      op.WellFormed 1 := by
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> decide
  rw [vmwAcceptProb_eq Nat.one_pos hwf1, vmwAcceptProb_eq Nat.one_pos hwf2,
    acceptProb_hadamard_interference.2.1, acceptProb_hadamard_interference.2.2]
  have hbc1 : ChannelOp.branchCount [.hadamard 0, .hadamard 0] = 2 := rfl
  have hbc2 : ChannelOp.branchCount [.hadamard 0, .measure 0, .hadamard 0] = 2 := rfl
  rw [hbc1, hbc2]
  constructor <;> norm_num

/-- Instantiating `vmwAcceptProb_eq` on `opsResetYes` (`acceptProb = 1`, `branchCount = 1`)
yields acceptance probability `9/16 > 1/2`. -/
example : ((vmwAcceptPMF 1 opsResetYes) true).toReal = 9 / 16 ∧
    (1 / 2 : ℝ) < ((vmwAcceptPMF 1 opsResetYes) true).toReal := by
  have hwf : ∀ op ∈ opsResetYes, op.WellFormed 1 := by
    intro op hop
    simp only [opsResetYes, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> decide
  rw [vmwAcceptProb_eq Nat.one_pos hwf, acceptProb_opsResetYes]
  have hbc : ChannelOp.branchCount opsResetYes = 1 := rfl
  rw [hbc]
  constructor <;> norm_num

/-- Instantiating `vmwAcceptProb_eq` on `opsResetNo` (`acceptProb = 0`, `branchCount = 1`)
yields acceptance probability `7/16 < 1/2`. -/
example : ((vmwAcceptPMF 1 opsResetNo) true).toReal = 7 / 16 ∧
    ((vmwAcceptPMF 1 opsResetNo) true).toReal < 1 / 2 := by
  have hwf : ∀ op ∈ opsResetNo, op.WellFormed 1 := by
    intro op hop
    simp only [opsResetNo, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> decide
  rw [vmwAcceptProb_eq Nat.one_pos hwf, acceptProb_opsResetNo]
  have hbc : ChannelOp.branchCount opsResetNo = 1 := rfl
  rw [hbc]
  constructor <;> norm_num

/-- Quantum word-RAM program using mid-circuit `hadamard`, `measure`, and `reset` to decide
`firstBitLang` on `1` qubit in constant time and space. -/
private def firstBitQProg : QuantumProgram .standard 3 :=
  [ .op (.const 0 0),
    .qop (.hadamard 0),
    .qop (.measure 0),
    .qop (.reset 0),
    .op (.const 1 1),
    .op (.load 2 1),
    .branch (.eq 2 1) 8,
    .halt,
    .qop (.not 0),
    .halt ]

private theorem firstBitLang_mem_BQTISP_RAM :
    firstBitLang ∈ BQTISP_RAM .standard idEnc (fun _ => 1) (fun _ => 1) := by
  refine ⟨12, 2, by omega, 3, firstBitQProg, fun x w hw _ => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  have hw2 : 2 ≤ w := by
    have : 1 ≤ Nat.log 2 x.length + 1 := Nat.succ_pos _
    unfold logWidth at hw
    omega
  have hfit1 : Fits w 1 := by
    unfold Fits
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  let d0 : Data 3 := Data.init (x.map Bool.toNat)
  let d1 : Data 3 := d0.set 0 0
  let d5 : Data 3 := d1.set 1 1
  let d6 : Data 3 := d5.set 2 (d5.mem 1)
  have hr0 : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨1, d1⟩ [] 1 :=
    QuantumRunsInSpace.tail (.refl _) (QuantumStep.op (by rfl)
      (by simp [Op.eval, Data.put_of_fits (fits_zero w), d1])
      (by simp [Op.probes, Probe.writes]))
  have hr0_val : d1.regs 0 = 0 := by simp [d1, Data.set]
  have hr1 : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨2, d1⟩ [.hadamard 0] 2 := by
    have hst : QuantumStep w 1 firstBitQProg ∅ ⟨1, d1⟩ ⟨2, d1⟩ (some (.hadamard 0)) := by
      have h := QuantumStep.qop (w := w) (q := 1) (p := firstBitQProg) (W := ∅)
        (s := ⟨1, d1⟩) (qo := .hadamard 0) rfl
        (by simp [QuantumRegOp.resolve, hr0_val, ChannelOp.WellFormed])
      simpa [QuantumRegOp.resolve, hr0_val] using h
    simpa using QuantumRunsInSpace.tail hr0 hst
  have hr2 : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨3, d1⟩
      [.hadamard 0, .measure 0] 3 := by
    have hst : QuantumStep w 1 firstBitQProg ∅ ⟨2, d1⟩ ⟨3, d1⟩ (some (.measure 0)) := by
      have h := QuantumStep.qop (w := w) (q := 1) (p := firstBitQProg) (W := ∅)
        (s := ⟨2, d1⟩) (qo := .measure 0) rfl
        (by simp [QuantumRegOp.resolve, hr0_val, ChannelOp.WellFormed])
      simpa [QuantumRegOp.resolve, hr0_val] using h
    simpa using QuantumRunsInSpace.tail hr1 hst
  have hr3 : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨4, d1⟩ opsResetNo 4 := by
    have hst : QuantumStep w 1 firstBitQProg ∅ ⟨3, d1⟩ ⟨4, d1⟩ (some (.reset 0)) := by
      have h := QuantumStep.qop (w := w) (q := 1) (p := firstBitQProg) (W := ∅)
        (s := ⟨3, d1⟩) (qo := .reset 0) rfl
        (by simp [QuantumRegOp.resolve, hr0_val, ChannelOp.WellFormed])
      simpa [QuantumRegOp.resolve, hr0_val] using h
    simpa [opsResetNo] using QuantumRunsInSpace.tail hr2 hst
  have hr4 : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨5, d5⟩ opsResetNo 5 := by
    simpa using QuantumRunsInSpace.tail hr3 (QuantumStep.op (by rfl)
      (by simp [Op.eval, Data.put_of_fits hfit1, d5])
      (by simp [Op.probes, Probe.writes]))
  have hd5_1 : d5.regs 1 = 1 := by simp [d5, Data.set]
  have hr5 : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨6, d6⟩ opsResetNo 6 := by
    simpa [hd5_1] using QuantumRunsInSpace.tail hr4 (QuantumStep.op (by rfl)
      (by simp [Op.eval, hd5_1, d6])
      (by simp [Op.probes, Probe.writes]))
  have hmem1 : d5.mem 1 = (x.getD 0 false).toNat := by
    change (x.map Bool.toNat).getD 0 0 = (x.getD 0 false).toNat
    cases x <;> rfl
  have hd6_0 : d6.regs 0 = 0 := by
    simp [d6, d5, d1, Data.set]
  have hd6_1 : d6.regs 1 = 1 := by
    simp [d6, d5, Data.set]
  have hd6_2 : d6.regs 2 = (x.getD 0 false).toNat := by
    simp [d6, Data.set, hmem1]
  by_cases hx : x ∈ firstBitLang
  · have hx1 : x.getD 0 false = true := hx
    have hbr : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨8, d6⟩ opsResetNo 7 := by
      have hst := QuantumStep.branch (w := w) (q := 1) (p := firstBitQProg) (W := ∅)
        (s := ⟨6, d6⟩) (c := .eq 2 1) (target := 8) rfl
      simp only [Cond.Holds, hd6_2, hd6_1, hx1, Bool.toNat_true, ↓reduceIte] at hst
      simpa using QuantumRunsInSpace.tail hr5 hst
    have hnot : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨9, d6⟩ opsResetYes 8 := by
      have hst : QuantumStep w 1 firstBitQProg ∅ ⟨8, d6⟩ ⟨9, d6⟩ (some (.not 0)) := by
        have h := QuantumStep.qop (w := w) (q := 1) (p := firstBitQProg) (W := ∅)
          (s := ⟨8, d6⟩) (qo := .not 0) rfl
          (by simp [QuantumRegOp.resolve, hd6_0, ChannelOp.WellFormed])
        simpa [QuantumRegOp.resolve, hd6_0] using h
      simpa [opsResetYes, opsResetNo] using QuantumRunsInSpace.tail hbr hst
    refine ⟨1, 9, ∅, opsResetYes, Nat.one_pos, ⟨⟨9, d6⟩, 8, hnot, rfl, rfl⟩,
      by dsimp only; omega, by simp, fun _ => ?_, fun h => absurd hx h⟩
    rw [acceptProb_opsResetYes]; norm_num
  · have hx0 : x.getD 0 false = false := Bool.eq_false_iff.mpr hx
    have hbr : QuantumRunsInSpace w 1 firstBitQProg ∅ ⟨0, d0⟩ ⟨7, d6⟩ opsResetNo 7 := by
      have hst := QuantumStep.branch (w := w) (q := 1) (p := firstBitQProg) (W := ∅)
        (s := ⟨6, d6⟩) (c := .eq 2 1) (target := 8) rfl
      simp only [Cond.Holds, hd6_2, hd6_1, hx0, Bool.toNat_false, zero_ne_one, ↓reduceIte] at hst
      simpa using QuantumRunsInSpace.tail hr5 hst
    refine ⟨1, 8, ∅, opsResetNo, Nat.one_pos, ⟨⟨7, d6⟩, 7, hbr, rfl, rfl⟩,
      by dsimp only; omega, by simp, fun h => absurd h hx, fun _ => ?_⟩
    rw [acceptProb_opsResetNo]; norm_num

/-- Non-vacuous `PrTISP_RAM` witness obtained directly from `BQTISP_RAM_subset_PrTISP_RAM`. -/
example : firstBitLang ∈ PrTISP_RAM .standard idEnc (fun _ => 1) (fun _ => 1) :=
  BQTISP_RAM_subset_PrTISP_RAM firstBitLang_mem_BQTISP_RAM

/-- Deterministic word-RAM program deciding `firstBitLang` in `3` steps and `0` written memory
words. -/
private def firstBitDetProg : Program .standard 2 :=
  [ .op (.const 0 1),
    .op (.load 1 0),
    .halt 1 ]

private theorem firstBitLang_mem_RAMTISP :
    firstBitLang ∈ RAMTISP .standard idEnc (fun _ => 1) (fun _ => 1) := by
  refine ⟨4, 2, by omega, 2, firstBitDetProg, fun x w hw _ => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  have hw2 : 2 ≤ w := by
    have : 1 ≤ Nat.log 2 x.length + 1 := Nat.succ_pos _
    unfold logWidth at hw
    omega
  have hfit1 : Fits w 1 := by
    unfold Fits
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  let d0 : Data 2 := Data.init (x.map Bool.toNat)
  let d1 : Data 2 := d0.set 0 1
  let d2 : Data 2 := d1.set 1 (d1.mem 1)
  have hmem1 : d1.mem 1 = (x.getD 0 false).toNat := by
    change (x.map Bool.toNat).getD 0 0 = (x.getD 0 false).toNat
    cases x <;> rfl
  have hs0 : step w firstBitDetProg ⟨0, d0⟩ = .next ⟨1, d1⟩ := by
    simp [step, firstBitDetProg, Op.eval, Data.put_of_fits hfit1, d1]
  have hs1 : step w firstBitDetProg ⟨1, d1⟩ = .next ⟨2, d2⟩ := by
    have h0 : d1.regs 0 = 1 := by simp [d1, Data.set]
    simp [step, firstBitDetProg, Op.eval, h0, d2]
  have hrun : RunsInWriteSet w firstBitDetProg ∅ ⟨0, d0⟩ ⟨2, d2⟩ 2 :=
    RunsInWriteSet.tail
      (RunsInWriteSet.tail (RunsInWriteSet.refl ⟨0, d0⟩) hs0
        (by simp [probes, firstBitDetProg, Op.probes, Probe.writes]))
      hs1
      (by simp [probes, firstBitDetProg, Op.probes, Probe.writes])
  have hd2_1 : d2.regs 1 = (x.getD 0 false).toNat := by
    simp [d2, Data.set, hmem1]
  have hhalt : step w firstBitDetProg ⟨2, d2⟩ = .halt (x.getD 0 false).toNat := by
    simp [step, firstBitDetProg, hd2_1]
  refine ⟨(x.getD 0 false).toNat, 3, ∅, ⟨⟨2, d2⟩, 2, hrun, hhalt, rfl⟩,
    by dsimp only; omega, by simp, Bool.toNat_le _, ?_⟩
  cases h : x.getD 0 false <;>
    simp only [firstBitLang, Set.mem_ofPred_eq, h, Bool.toNat_false, Bool.toNat_true,
      zero_ne_one, Bool.false_eq_true]

example : firstBitLang ∈ PrTISP_RAM .standard idEnc (fun _ => 1) (fun _ => 1) :=
  RAMTISP_subset_PrTISP_RAM firstBitLang_mem_RAMTISP

example : firstBitLang ∈ BQTISP_RAM .standard idEnc (fun _ => 1) (fun _ => 1) :=
  RAMTISP_subset_BQTISP_RAM firstBitLang_mem_RAMTISP

end Cslib.Complexity.Tests.VMWSimulation
