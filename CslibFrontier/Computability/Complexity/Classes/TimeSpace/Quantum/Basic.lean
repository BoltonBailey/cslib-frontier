/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.ChannelCode
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Basic
public import CslibFrontier.Computability.WordRAM.Randomized.Defs
import Mathlib.Tactic.NormNum

/-!
# Random-access quantum and unbounded-error probabilistic time–space (`BQTISP_RAM`, `PrTISP_RAM`)

This supporting definitions module defines canonical random-access simultaneous time-and-space
complexity classes over the word RAM (`Cslib.WordRAM`), together with baseline deterministic
embeddings used by downstream probabilistic and quantum time–space simulations
(`ArithmeticNepomnjascii.CRT`, `TimeSpace.Quantum.VMWSimulation`). It builds directly on canonical
`Cslib.WordRAM.RAMTISP`
(`CslibFrontier/Computability/Complexity/Classes/TimeSpace/WordRAMTISP/Basic.lean`) and canonical
real-channel density-matrix semantics `Cslib.Quantum.RealChannelStep`
(`CslibFrontier/Computability/Circuit/Quantum/ChannelCode.lean`):

* `Cslib.Complexity.PrTISP_RAM`: unbounded-error probabilistic word-RAM simultaneous time and
  write-footprint space (strict majority acceptance; ties reject), matching the majority
  convention of [Gill1977] and [vanMelkebeekWatson2012].
* `Cslib.Complexity.BQTISP_RAM`: bounded-error random-access quantum word-RAM simultaneous time
  and space over the real universal gate set `{H, NOT, CNOT, Toffoli}` (`Cslib.Quantum.GateCode`)
  with native mid-circuit computational-basis measurements, qubit resets to `|0⟩`, and
  classically controlled NOT and Hadamard gates, charging both classical write-footprint words and
  active qubits to the space bound [vanMelkebeekWatson2012], [Watrous2003].

## Main definitions

* `Cslib.Quantum.ChannelOp`, `Cslib.Quantum.ChannelOp.WellFormed`,
  `Cslib.Quantum.ChannelOp.toRealChannelStep`, `Cslib.Quantum.ChannelOp.applyDM`,
  `Cslib.Quantum.ChannelOp.evalDM`, `Cslib.Quantum.ChannelOp.acceptProb`: density-matrix CPTP
  semantics over `{H, NOT, CNOT, Toffoli}` with mid-circuit measurements, resets, and classical
  control, delegating directly to `Cslib.Quantum.RealChannelStep`.
* `Cslib.WordRAM.RandRunsInWriteSet`, `Cslib.WordRAM.randAcceptProb`: pathwise write-footprint
  tracking and acceptance probability for randomized word-RAM executions.
* `Cslib.Complexity.PrTISP_RAM`: unbounded-error probabilistic random-access time–space class.
* `Cslib.Quantum.QuantumRegOp`, `Cslib.Quantum.QuantumInstr`, `Cslib.Quantum.QuantumProgram`,
  `Cslib.Quantum.QuantumExecInSpace`: random-access quantum word-RAM model.
* `Cslib.Complexity.BQTISP_RAM`: bounded-error random-access quantum time–space class.

## Main results

* `Cslib.Quantum.ChannelOp.isDensityMatrix_evalDM`, `Cslib.Quantum.ChannelOp.acceptProb_nonneg`,
  `Cslib.Quantum.ChannelOp.acceptProb_le_one`: CPTP preservation and probability bounds.
* `Cslib.Complexity.PrTISP_RAM_mono_of_le_mul_add`,
  `Cslib.Complexity.BQTISP_RAM_mono_of_le_mul_add`: monotonicity up to affine scaling.
* `Cslib.Complexity.RAMTISP_subset_PrTISP_RAM`: canonical deterministic random-access time–space
  `Cslib.WordRAM.RAMTISP` embeds into unbounded-error probabilistic random-access time–space.
* `Cslib.Complexity.RAMTISP_subset_BQTISP_RAM`: canonical deterministic random-access time–space
  `Cslib.WordRAM.RAMTISP` embeds into bounded-error random-access quantum time–space using a single
  output qubit.

## Model scope

* `PrTISP_RAM` measures time by word-RAM steps and space by the cardinality of the memory
  write-footprint `W.card` (distinct memory words written across all supported paths) at
  logarithmic word width `w ≥ logWidth k n = k * (Nat.log 2 n + 1)`.
* `BQTISP_RAM` uses a deterministic classical word-RAM controller that emits a well-formed list of
  `ChannelOp`s on a `q`-qubit register and charges `W.card + q` to the space bound. Classical
  branching depends on the input and classical memory rather than mid-circuit measurement outcomes,
  while local classical feedback on the quantum register is provided by `condNot` and
  `condHadamard`.

## References

* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
* [J. Watrous, *On the complexity of simulating space-bounded quantum computations*][Watrous2003]
* [J. Gill, *Computational complexity of probabilistic Turing machines*][Gill1977]
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped ComplexOrder

/-! ### Real-basis quantum channel operations with mid-circuit measurements and resets -/

/-- Elementary quantum channel operation over `{H, NOT, CNOT, Toffoli}` together with mid-circuit
computational-basis projective measurement, qubit reset to `|0⟩`, and classically controlled NOT
and Hadamard gates. -/
inductive ChannelOp where
  /-- Hadamard gate on wire `target`. -/
  | hadamard (target : ℕ)
  /-- Pauli-`X` (NOT) gate on wire `target`. -/
  | not (target : ℕ)
  /-- CNOT gate with control `ctrl` and target `target`. -/
  | cnot (ctrl target : ℕ)
  /-- Toffoli gate with controls `ctrl₁`, `ctrl₂` and target `target`. -/
  | toffoli (ctrl₁ ctrl₂ target : ℕ)
  /-- Mid-circuit computational-basis projective measurement (dephasing) on `target`. -/
  | measure (target : ℕ)
  /-- Mid-circuit computational-basis measurement and reset of `target` to `|0⟩`. -/
  | reset (target : ℕ)
  /-- Measure `ctrl` in the computational basis; if `1`, flip `target`. -/
  | condNot (ctrl target : ℕ)
  /-- Measure `ctrl` in the computational basis; if `1`, apply Hadamard to `target`. -/
  | condHadamard (ctrl target : ℕ)
  deriving DecidableEq, Repr

namespace ChannelOp

/-- Well-formedness of a `ChannelOp` on a `q`-qubit register: all referenced wires lie below `q`
and distinct roles act on distinct wires. -/
@[expose] def WellFormed (q : ℕ) : ChannelOp → Prop
  | .hadamard t => t < q
  | .not t => t < q
  | .cnot c t => c < q ∧ t < q ∧ c ≠ t
  | .toffoli c₁ c₂ t => c₁ < q ∧ c₂ < q ∧ t < q ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .measure t => t < q
  | .reset t => t < q
  | .condNot c t => c < q ∧ t < q ∧ c ≠ t
  | .condHadamard c t => c < q ∧ t < q ∧ c ≠ t

instance (q : ℕ) : DecidablePred (WellFormed q)
  | .hadamard _ => inferInstanceAs (Decidable (_ < q))
  | .not _ => inferInstanceAs (Decidable (_ < q))
  | .cnot _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .toffoli _ _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  | .measure _ => inferInstanceAs (Decidable (_ < q))
  | .reset _ => inferInstanceAs (Decidable (_ < q))
  | .condNot _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .condHadamard _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Number of Hadamard-branching operations (`hadamard` and `condHadamard`) in a channel list. -/
@[expose] def branchCount : List ChannelOp → ℕ
  | [] => 0
  | .hadamard _ :: rest => branchCount rest + 1
  | .condHadamard _ _ :: rest => branchCount rest + 1
  | _ :: rest => branchCount rest

/-- Map a `ChannelOp` to the canonical real channel step `Cslib.Quantum.RealChannelStep`. -/
@[expose] def toRealChannelStep : ChannelOp → RealChannelStep
  | .hadamard t => .gate ⟨true, t, []⟩
  | .not t => .gate ⟨false, t, []⟩
  | .cnot c t => .gate ⟨false, t, [c]⟩
  | .toffoli c₁ c₂ t => .gate ⟨false, t, [c₁, c₂]⟩
  | .measure t => .measure t
  | .reset t => .reset t
  | .condNot c t => .condGate c ⟨false, t, []⟩
  | .condHadamard c t => .condGate c ⟨true, t, []⟩

/-- Apply one `ChannelOp` to a `q`-qubit density matrix via `RealChannelStep.applyDM`. -/
@[expose] noncomputable def applyDM (q : ℕ) (op : ChannelOp)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  op.toRealChannelStep.applyDM q ρ

/-- Run a sequence of channel operations in list order on a `q`-qubit density matrix. -/
@[expose] noncomputable def runDM (q : ℕ) (ops : List ChannelOp)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  RealChannelStep.runDM q (ops.map toRealChannelStep) ρ

/-- Final density matrix of `ops` started from `|0^q⟩⟨0^q|`. -/
@[expose] noncomputable def evalDM (q : ℕ) (ops : List ChannelOp) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  RealChannelStep.evalDM q (ops.map toRealChannelStep)

/-- Acceptance probability of `ops` on `q` qubits: probability of measuring `1` on qubit `0`. -/
@[expose] noncomputable def acceptProb (q : ℕ) (ops : List ChannelOp) : ℝ :=
  RealChannelStep.acceptProb q (ops.map toRealChannelStep)

@[simp] theorem runDM_nil (q : ℕ) (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    runDM q [] ρ = ρ := rfl

@[simp] theorem runDM_cons (q : ℕ) (op : ChannelOp) (ops : List ChannelOp)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    runDM q (op :: ops) ρ = runDM q ops (op.applyDM q ρ) := rfl

theorem runDM_append (q : ℕ) (ops₁ ops₂ : List ChannelOp)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    runDM q (ops₁ ++ ops₂) ρ = runDM q ops₂ (runDM q ops₁ ρ) := by
  simp only [runDM, List.map_append, RealChannelStep.runDM_append]

private def toChannelOpCode : ChannelOp → ChannelOpCode
  | .hadamard t => .unitary ⟨false, ⟨true, t, []⟩⟩
  | .not t => .unitary ⟨false, ⟨false, t, []⟩⟩
  | .cnot c t => .unitary ⟨false, ⟨false, t, [c]⟩⟩
  | .toffoli c₁ c₂ t => .unitary ⟨false, ⟨false, t, [c₁, c₂]⟩⟩
  | .measure t => .measure t
  | .reset t => .reset t
  | .condNot c t => .condGate c ⟨false, ⟨false, t, []⟩⟩
  | .condHadamard c t => .condGate c ⟨false, ⟨true, t, []⟩⟩

private theorem wellFormed_toChannelOpCode {q : ℕ} {op : ChannelOp} (hwf : op.WellFormed q) :
    op.toChannelOpCode.WellFormed q := by
  cases op <;>
    simp [WellFormed, toChannelOpCode, ChannelOpCode.WellFormed, PhaseGateCode.WellFormed,
      GateCode.WellFormed, PhaseGateCode.qubits, GateCode.qubits] at hwf ⊢ <;>
    grind

private theorem applyDM_eq_channelOpCode (q : ℕ) (op : ChannelOp)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    op.applyDM q ρ = op.toChannelOpCode.applyDM q ρ := by
  cases op <;> rfl

private theorem runDM_eq_channelOpCode (q : ℕ) (ops : List ChannelOp)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    runDM q ops ρ = ChannelOpCode.runDM q (ops.map toChannelOpCode) ρ := by
  induction ops generalizing ρ <;>
    simp [ChannelOpCode.runDM_nil, ChannelOpCode.runDM_cons, applyDM_eq_channelOpCode, *]

private theorem evalDM_eq_channelOpCode (q : ℕ) (ops : List ChannelOp) :
    evalDM q ops = ChannelOpCode.evalDM q (ops.map toChannelOpCode) :=
  runDM_eq_channelOpCode q ops _

private theorem acceptProb_eq_channelOpCode (q : ℕ) (ops : List ChannelOp) :
    acceptProb q ops = ChannelOpCode.acceptProb q (ops.map toChannelOpCode) := by
  simp only [acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb,
    ChannelOpCode.acceptProb, ChannelOpCode.onesProb]
  rw [← evalDM, evalDM_eq_channelOpCode]

/-- Every well-formed `ChannelOp` is CPTP and preserves density matrices. -/
theorem isDensityMatrix_applyDM {q : ℕ} {op : ChannelOp} (hwf : op.WellFormed q)
    {ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (op.applyDM q ρ) :=
  applyDM_eq_channelOpCode q op ρ ▸
    ChannelOpCode.isDensityMatrix_applyDM (wellFormed_toChannelOpCode hwf) hρ

/-- Running any well-formed list of `ChannelOp`s preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_runDM {q : ℕ} {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q)
    {ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (runDM q ops ρ) :=
  runDM_eq_channelOpCode q ops ρ ▸ ChannelOpCode.isDensityMatrix_runDM
    (List.forall_mem_map.mpr fun _ h => wellFormed_toChannelOpCode (hwf _ h)) hρ

/-- The final density matrix of a well-formed channel circuit is valid. -/
theorem isDensityMatrix_evalDM {q : ℕ} {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    IsDensityMatrix (evalDM q ops) :=
  evalDM_eq_channelOpCode q ops ▸ ChannelOpCode.isDensityMatrix_evalDM
    (List.forall_mem_map.mpr fun _ h => wellFormed_toChannelOpCode (hwf _ h))

/-- Acceptance probability of a well-formed channel circuit is nonnegative. -/
theorem acceptProb_nonneg {q : ℕ} {ops : List ChannelOp} (hwf : ∀ op ∈ ops, op.WellFormed q) :
    0 ≤ acceptProb q ops :=
  acceptProb_eq_channelOpCode q ops ▸ ChannelOpCode.onesProb_nonneg
    (List.forall_mem_map.mpr fun _ h => wellFormed_toChannelOpCode (hwf _ h)) [0]

/-- Acceptance probability of a well-formed channel circuit is at most `1`. -/
theorem acceptProb_le_one {q : ℕ} {ops : List ChannelOp} (hwf : ∀ op ∈ ops, op.WellFormed q) :
    acceptProb q ops ≤ 1 :=
  acceptProb_eq_channelOpCode q ops ▸ ChannelOpCode.onesProb_le_one
    (List.forall_mem_map.mpr fun _ h => wellFormed_toChannelOpCode (hwf _ h)) [0]

/-- Empty channel circuit on `1` qubit accepts with probability `0`. -/
theorem acceptProb_one_nil : acceptProb 1 [] = 0 := by
  simp only [acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb,
    RealChannelStep.evalDM, List.map_nil, RealChannelStep.runDM_nil, onesAt, Complex.re_sum]
  refine Finset.sum_eq_zero fun y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton, forall_eq] at hy
  simp [pureState_apply, ket_apply,
    show y ≠ inputState 1 [] from fun h => by simp [h, inputState] at hy]

/-- Single `not 0` channel on `1` qubit accepts with probability `1`. -/
theorem acceptProb_one_not : acceptProb 1 [.not 0] = 1 := by
  have hnil : Cslib.Quantum.acceptProb 1 [] [] = 0 :=
    (PhaseGateCode.acceptProb_ofCodes 1 [] []).symm.trans <|
      (ChannelOpCode.acceptProb_map_unitary 1 []).symm.trans <|
        (acceptProb_eq_channelOpCode 1 []).symm.trans acceptProb_one_nil
  have h1 : Cslib.Quantum.acceptProb 1 [⟨false, 0, []⟩] [] = 1 := by
    simpa [hnil] using Cslib.Quantum.acceptProb_append_not (m := 1) (by omega) [] []
  exact (acceptProb_eq_channelOpCode 1 [.not 0]).trans <|
    (ChannelOpCode.acceptProb_map_unitary 1 [⟨false, ⟨false, 0, []⟩⟩]).trans <|
      (PhaseGateCode.acceptProb_ofCodes 1 [⟨false, 0, []⟩] []).trans h1

end ChannelOp

end Cslib.Quantum

namespace Cslib.WordRAM

open scoped ENNReal

variable {B : Basis} {r : ℕ}

/-! ### Pathwise write-footprint tracking for randomized word-RAM runs -/

/-- Every memory store executed along every supported path of `runRand w p T cfg` targets an
address in `W`. -/
@[expose] def RandRunsInWriteSet (w : ℕ) (p : Program B r) (W : Finset ℕ) :
    ℕ → RandCfg r → Prop
  | 0, _ => True
  | T + 1, cfg =>
    (match cfg with
     | .running s => Probe.writes (probes p s) ⊆ W
     | _ => True) ∧
    ∀ cfg' ∈ (stepRand w p cfg).support, RandRunsInWriteSet w p W T cfg'

namespace RandRunsInWriteSet

/-- Monotonicity of `RandRunsInWriteSet` in the write set `W`. -/
theorem mono {w T : ℕ} {p : Program B r} {W W' : Finset ℕ} {cfg : RandCfg r}
    (hW : W ⊆ W') (h : RandRunsInWriteSet w p W T cfg) :
    RandRunsInWriteSet w p W' T cfg := by
  induction T generalizing cfg with
  | zero => trivial
  | succ T ih =>
    exact ⟨by cases cfg with | running _ => exact h.1.trans hW | _ => trivial,
      fun _ hm => ih (h.2 _ hm)⟩

/-- A halted configuration writes no further memory cells at any horizon. -/
theorem halted (w T : ℕ) (p : Program B r) (W : Finset ℕ) (v : ℕ) (d : Data r) :
    RandRunsInWriteSet w p W T (.halted v d) := by
  induction T with
  | zero => trivial
  | succ T ih =>
    exact ⟨trivial,
      fun _ hm => OracleComp.eq_of_mem_supportWith_pure (stepRand_halted v d ▸ hm) ▸ ih⟩

/-- A faulted configuration writes no further memory cells at any horizon. -/
theorem faulted (w T : ℕ) (p : Program B r) (W : Finset ℕ) :
    RandRunsInWriteSet w p W T .faulted := by
  induction T with
  | zero => trivial
  | succ T ih =>
    exact ⟨trivial, fun _ hm => OracleComp.eq_of_mem_supportWith_pure (stepRand_faulted ▸ hm) ▸ ih⟩

/-- Additive composition of write-set-bounded randomized runs. -/
theorem add {w T₁ T₂ : ℕ} {p : Program B r} {W : Finset ℕ} {cfg : RandCfg r}
    (h₁ : RandRunsInWriteSet w p W T₁ cfg)
    (h₂ : ∀ cfg' ∈ (runRand w p T₁ cfg).support, RandRunsInWriteSet w p W T₂ cfg') :
    RandRunsInWriteSet w p W (T₁ + T₂) cfg := by
  induction T₁ generalizing cfg with
  | zero =>
    rw [Nat.zero_add]
    exact h₂ cfg (runRand_zero w p cfg ▸ rfl)
  | succ T₁ ih =>
    rw [Nat.succ_add]
    exact ⟨h₁.1, fun _ hm => ih (h₁.2 _ hm) fun _ hm' =>
      h₂ _ (runRand_succ w p T₁ cfg ▸ OracleComp.mem_supportWith_bind_iff.mpr ⟨_, hm, hm'⟩)⟩

/-- Increasing the horizon preserves `RandRunsInWriteSet` once every path has halted within `T`. -/
theorem of_randHaltsWithin {w T T' : ℕ} {p : Program B r} {W : Finset ℕ} {s : State r}
    (hW : RandRunsInWriteSet w p W T (.running s)) (hhalt : RandHaltsWithin w p s T)
    (hT : T ≤ T') :
    RandRunsInWriteSet w p W T' (.running s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  exact hW.add fun _ hm => match hhalt _ hm with | ⟨v, d, h⟩ => h ▸ halted w k p W v d

end RandRunsInWriteSet

/-- Predicate selecting randomized configurations halted with accepting output `1`. -/
@[expose] def RandCfg.isAccept : RandCfg r → Bool
  | .halted 1 _ => true
  | _ => false

/-- Acceptance probability of running `p` for `T` steps at word size `w` on `input`:
probability of halting with output `1`. -/
@[expose] noncomputable def randAcceptProb (w : ℕ) (p : Program B r) (T : ℕ)
    (input : List ℕ) : ℝ :=
  (((evalRand w p T (.init input)).map RandCfg.isAccept) true).toReal

/-- Increasing the step horizon preserves `randAcceptProb` once every path has halted within `T`. -/
theorem randAcceptProb_eq_of_randHaltsWithin {w T T' : ℕ} {p : Program B r} {input : List ℕ}
    (hhalt : RandHaltsWithin w p (.init input) T) (hT : T ≤ T') :
    randAcceptProb w p T' input = randAcceptProb w p T input := by
  simp only [randAcceptProb, evalRand_eq_of_randHaltsWithin hhalt hT]

/-- A deterministic halting run with output `v ∈ {0, 1}` gives acceptance probability `1` if `v = 1`
and `0` if `v = 0`. -/
theorem randAcceptProb_of_runs_halt {w m T : ℕ} {p : Program B r} {input : List ℕ} {t : State r}
    {v : ℕ} (hrun : Runs w p (.init input) t m) (hhalt : step w p t = .halt v) (hT : m + 1 ≤ T)
    (hv : v ≤ 1) :
    randAcceptProb w p T input = if v = 1 then 1 else 0 := by
  rw [randAcceptProb, evalRand, runRand_eq_pure_halted_of_runs_halt hrun hhalt hT,
    ProbComp.eval_pure, PMF.pure_map]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    simp [RandCfg.isAccept]

private theorem step_eq_halt {w : ℕ} {p : Program B r} {t : State r} {v : ℕ}
    (h : step w p t = .halt v) :
    ∃ i, p[t.pc]? = some (.halt i) ∧ t.data.regs i = v := by
  unfold step at h
  cases hp : p[t.pc]? with
  | none => simp [hp] at h
  | some ins =>
    cases ins with
    | op o => cases ho : o.eval w t.data <;> simp [hp, ho] at h
    | halt i => exact ⟨i, rfl, by simpa [hp] using h⟩
    | _ => simp [hp] at h

/-- A deterministic write-bounded run satisfies `RandRunsInWriteSet` on the same horizon. -/
theorem RunsInWriteSet.randRunsInWriteSet {w m : ℕ} {p : Program B r} {W : Finset ℕ}
    {s t : State r} (h : RunsInWriteSet w p W s t m) :
    RandRunsInWriteSet w p W m (.running s) := by
  induction h with
  | refl => trivial
  | @tail _ _ _ hru _ hw ih =>
    exact ih.add fun _ hm =>
      OracleComp.eq_of_mem_supportWith_pure (runRand_eq_pure_running_of_runs hru.runs ▸ hm) ▸
        ⟨hw, fun _ _ => trivial⟩

/-- A deterministic write-bounded run followed by a halting step satisfies `RandRunsInWriteSet`
for the full `m + 1`-step execution. -/
theorem RunsInWriteSet.randRunsInWriteSet_of_halt {w m : ℕ} {p : Program B r} {W : Finset ℕ}
    {s t : State r} {v : ℕ} (h : RunsInWriteSet w p W s t m) (hhalt : step w p t = .halt v) :
    RandRunsInWriteSet w p W (m + 1) (.running s) := by
  obtain ⟨i, hi, -⟩ := step_eq_halt hhalt
  exact h.randRunsInWriteSet.add fun _ hm =>
    OracleComp.eq_of_mem_supportWith_pure (runRand_eq_pure_running_of_runs h.runs ▸ hm) ▸
      ⟨by simp [probes, hi, Probe.writes], fun _ _ => trivial⟩

/-- Lift a deterministic write-bounded halting run (`RunsInWriteSet`) to randomized execution
(`runRand`): every supported path halts within `m + 1` steps, stays inside `W` over any horizon
`T ≥ m + 1`, and strictly exceeds acceptance probability `1 / 2` iff the halting output is `1`. -/
theorem RunsInWriteSet.toRand_of_halt {w m T : ℕ} {p : Program B r} {W : Finset ℕ}
    {input : List ℕ} {t : State r} {v : ℕ}
    (hrun : RunsInWriteSet w p W (.init input) t m) (hhalt : step w p t = .halt v)
    (hT : m + 1 ≤ T) :
    RandHaltsWithin w p (.init input) (m + 1) ∧
    RandRunsInWriteSet w p W T (.running (.init input)) ∧
    ((1 / 2 : ℝ) < randAcceptProb w p T input ↔ v = 1) := by
  have hrh : RandHaltsWithin w p (.init input) (m + 1) := fun _ hm =>
    OracleComp.eq_of_mem_supportWith_pure
      (runRand_eq_pure_halted_of_runs_halt hrun.runs hhalt le_rfl ▸ hm) ▸ ⟨v, t.data, rfl⟩
  refine ⟨hrh, (hrun.randRunsInWriteSet_of_halt hhalt).of_randHaltsWithin hrh hT, ?_⟩
  rw [randAcceptProb, evalRand, runRand_eq_pure_halted_of_runs_halt hrun.runs hhalt hT,
    ProbComp.eval_pure, PMF.pure_map]
  rcases v with _ | _ | n <;> simp [RandCfg.isAccept]
  norm_num

end Cslib.WordRAM

namespace Cslib.Quantum

open Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-! ### Random-access quantum word-RAM instructions and execution semantics -/

/-- Register-addressed elementary quantum channel operation using classical registers `Fin r`
for random-access qubit addressing. -/
inductive QuantumRegOp (r : ℕ) where
  /-- Hadamard gate on the qubit indexed by register `target`. -/
  | hadamard (target : Fin r)
  /-- Pauli-`X` (NOT) gate on the qubit indexed by register `target`. -/
  | not (target : Fin r)
  /-- CNOT gate with control register `ctrl` and target register `target`. -/
  | cnot (ctrl target : Fin r)
  /-- Toffoli gate with control registers `ctrl₁`, `ctrl₂` and target register `target`. -/
  | toffoli (ctrl₁ ctrl₂ target : Fin r)
  /-- Mid-circuit computational-basis measurement on the qubit indexed by `target`. -/
  | measure (target : Fin r)
  /-- Mid-circuit measurement and reset to `|0⟩` of the qubit indexed by `target`. -/
  | reset (target : Fin r)
  /-- Classically controlled NOT from `ctrl` to `target`. -/
  | condNot (ctrl target : Fin r)
  /-- Classically controlled Hadamard from `ctrl` to `target`. -/
  | condHadamard (ctrl target : Fin r)
  deriving DecidableEq, Repr

/-- Resolve a register-addressed quantum operation against the current classical register file. -/
@[expose] def QuantumRegOp.resolve {r : ℕ} (d : Data r) : QuantumRegOp r → ChannelOp
  | .hadamard t => .hadamard (d.regs t)
  | .not t => .not (d.regs t)
  | .cnot c t => .cnot (d.regs c) (d.regs t)
  | .toffoli c₁ c₂ t => .toffoli (d.regs c₁) (d.regs c₂) (d.regs t)
  | .measure t => .measure (d.regs t)
  | .reset t => .reset (d.regs t)
  | .condNot c t => .condNot (d.regs c) (d.regs t)
  | .condHadamard c t => .condHadamard (d.regs c) (d.regs t)

/-- An instruction of a random-access quantum word RAM over basis `B` with `r` classical
registers: either a deterministic classical word-RAM instruction or a register-addressed quantum
channel operation. -/
inductive QuantumInstr (B : Basis) (r : ℕ) where
  /-- Classical data operation (`const`, `copy`, `alu`, `load`, `store`). -/
  | op (o : Op B r)
  /-- Unconditional jump. -/
  | jump (target : ℕ)
  /-- Conditional branch. -/
  | branch (cond : Cond r) (target : ℕ)
  /-- Halt and measure qubit `0` of the quantum register. -/
  | halt
  /-- Apply a register-addressed quantum channel operation. -/
  | qop (qo : QuantumRegOp r)
  deriving DecidableEq

/-- A random-access quantum word-RAM program over basis `B` with `r` classical registers. -/
abbrev QuantumProgram (B : Basis) (r : ℕ) := List (QuantumInstr B r)

/-- Single continuing step of a random-access quantum word RAM on `q` qubits at word size `w`,
recording its classical write footprint `W` and optional emitted well-formed `ChannelOp`. -/
inductive QuantumStep (w q : ℕ) (p : QuantumProgram B r) (W : Finset ℕ) :
    State r → State r → Option ChannelOp → Prop where
  /-- Classical data operation whose write footprint lies in `W`. -/
  | op {s : State r} {o : Op B r} {d' : Data r} :
      p[s.pc]? = some (.op o) → o.eval w s.data = some d' →
      Probe.writes (o.probes s.data) ⊆ W →
      QuantumStep w q p W s ⟨s.pc + 1, d'⟩ none
  /-- Unconditional jump. -/
  | jump {s : State r} {target : ℕ} :
      p[s.pc]? = some (.jump target) →
      QuantumStep w q p W s ⟨target, s.data⟩ none
  /-- Conditional branch. -/
  | branch {s : State r} {c : Cond r} {target : ℕ} :
      p[s.pc]? = some (.branch c target) →
      QuantumStep w q p W s ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩ none
  /-- Well-formed register-addressed quantum channel operation on `q` qubits. -/
  | qop {s : State r} {qo : QuantumRegOp r} :
      p[s.pc]? = some (.qop qo) →
      (qo.resolve s.data).WellFormed q →
      QuantumStep w q p W s ⟨s.pc + 1, s.data⟩ (some (qo.resolve s.data))

/-- Multi-step continuing run of a random-access quantum word RAM inside write set `W`,
accumulating the emitted well-formed `ChannelOp` sequence in execution order. -/
inductive QuantumRunsInSpace (w q : ℕ) (p : QuantumProgram B r) (W : Finset ℕ) :
    State r → State r → List ChannelOp → ℕ → Prop where
  /-- Zero continuing steps emit no channel operations. -/
  | refl (s : State r) : QuantumRunsInSpace w q p W s s [] 0
  /-- Appending one continuing step. -/
  | tail {s u t : State r} {ops : List ChannelOp} {opt : Option ChannelOp} {n : ℕ} :
      QuantumRunsInSpace w q p W s u ops n →
      QuantumStep w q p W u t opt →
      QuantumRunsInSpace w q p W s t (ops ++ opt.toList) (n + 1)

/-- Halting execution of a random-access quantum word RAM on `q` qubits from `s`, using
classical write footprint `W`, emitting channel sequence `ops`, and halting after `n` steps
(including the final `halt`). -/
@[expose] def QuantumExecInSpace (w q : ℕ) (p : QuantumProgram B r) (W : Finset ℕ)
    (s : State r) (ops : List ChannelOp) (n : ℕ) : Prop :=
  ∃ t m, QuantumRunsInSpace w q p W s t ops m ∧ p[t.pc]? = some .halt ∧ n = m + 1

/-- Every channel operation emitted along a `QuantumRunsInSpace` run is well formed on `q`
qubits. -/
theorem QuantumRunsInSpace.wellFormed {w q n : ℕ} {p : QuantumProgram B r} {W : Finset ℕ}
    {s t : State r} {ops : List ChannelOp} (h : QuantumRunsInSpace w q p W s t ops n) :
    ∀ op ∈ ops, op.WellFormed q := by
  induction h with
  | refl => simp
  | tail _ hstep ih => cases hstep <;> simp_all [or_imp]

/-- Every channel operation emitted along a `QuantumExecInSpace` execution is well formed on `q`
qubits. -/
theorem QuantumExecInSpace.wellFormed {w q n : ℕ} {p : QuantumProgram B r} {W : Finset ℕ}
    {s : State r} {ops : List ChannelOp} (h : QuantumExecInSpace w q p W s ops n) :
    ∀ op ∈ ops, op.WellFormed q :=
  h.elim fun _ ⟨_, hr, _, _⟩ => hr.wellFormed

/-- Word-boundedness is preserved by every continuing step of a quantum word RAM. -/
theorem QuantumStep.bounded {w q : ℕ} {p : QuantumProgram B r} {W : Finset ℕ}
    {s t : State r} {opt : Option ChannelOp} (h : QuantumStep w q p W s t opt)
    (hs : s.data.Bounded w) : t.data.Bounded w := by
  cases h with
  | op _ ho _ => exact hs.op ho
  | _ => exact hs

/-- Word-boundedness is preserved throughout `QuantumRunsInSpace`. -/
theorem QuantumRunsInSpace.bounded {w q n : ℕ} {p : QuantumProgram B r} {W : Finset ℕ}
    {s t : State r} {ops : List ChannelOp} (h : QuantumRunsInSpace w q p W s t ops n)
    (hs : s.data.Bounded w) : t.data.Bounded w := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact hstep.bounded ih

end Cslib.Quantum

namespace Cslib.Complexity

open Cslib.WordRAM Cslib.Quantum

variable {B : Basis} {r : ℕ} {α : Type} {enc : α ↪ List Bool}

/-! ### Random-access probabilistic and quantum time–space classes -/

/-- A fixed randomized word-RAM program decides `A` by strict majority within `time` instructions
and union write-footprint `space` at every admitted fitting word width: every supported coin branch
halts cleanly within `time`, all branches together write only inside a single branch-independent
set `W` of cardinality `≤ space` (`RandRunsInWriteSet`), and the program accepts with probability
strictly exceeding `1 / 2` iff `a ∈ A` (ties reject). -/
@[expose] def PrRAMDecidesInTimeAndSpace (p : Program B r) (encode : ℕ → α → List ℕ)
    (A : Set α) (time space : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∀ a w, allowed a w → InputFits w (encode w a) →
    ∃ W : Finset ℕ,
      RandHaltsWithin w p (.init (encode w a)) (time a w) ∧
      RandRunsInWriteSet w p W (time a w) (.running (.init (encode w a))) ∧
      W.card ≤ space a w ∧
      (a ∈ A ↔ (1 / 2 : ℝ) < randAcceptProb w p (time a w) (encode w a))

/-- **Unbounded-error probabilistic random-access time–space (`PrTISP_RAM`).** Problems decided
by strict majority by one fixed randomized word-RAM program over basis `B` within `c * t n + c`
instructions, with a single write-footprint set `W` of cardinality at most `c * s n + c` covering
all memory words written across all supported random coin branches (`RandRunsInWriteSet`), at every
word size `w ≥ logWidth k n`. -/
@[expose, nolint defsWithUnderscore] def PrTISP_RAM (B : Basis) (enc : α ↪ List Bool)
    (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c k, 0 < k ∧ ∃ (r : ℕ) (p : Program B r),
    PrRAMDecidesInTimeAndSpace p (fun _ a => (enc a).map Bool.toNat) A
      (fun a _ => c * t (enc a).length + c)
      (fun a _ => c * s (enc a).length + c)
      (fun a w => logWidth k (enc a).length ≤ w) ∧
    InputAdmissible (fun _ a => (enc a).map Bool.toNat)
      (fun a w => logWidth k (enc a).length ≤ w)}

/-- A fixed measurement-oblivious random-access quantum word-RAM program decides `A` with bounded
error (`≥ 2/3` on members, `≤ 1/3` on non-members) within `time` total steps and `space` combined
classical written words plus active qubits (`W.card + q ≤ space`, `0 < q`) at every admitted
fitting word width. The classical controller does not read mid-circuit measurement outcomes
(`QuantumStep.qop` leaves classical registers and memory unchanged). -/
@[expose] def BQRAMDecidesInTimeAndSpace (p : QuantumProgram B r) (encode : ℕ → α → List ℕ)
    (A : Set α) (time space : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∀ a w, allowed a w → InputFits w (encode w a) →
    ∃ q n W ops, 0 < q ∧
      QuantumExecInSpace w q p W (.init (encode w a)) ops n ∧
      n ≤ time a w ∧ W.card + q ≤ space a w ∧
      (a ∈ A → (2 / 3 : ℝ) ≤ ChannelOp.acceptProb q ops) ∧
      (a ∉ A → ChannelOp.acceptProb q ops ≤ (1 / 3 : ℝ))

/-- **Bounded-error random-access quantum time–space (`BQTISP_RAM`).** Problems decided with
bounded error by one fixed measurement-oblivious random-access quantum word-RAM program over
basis `B` and the `{H, NOT, CNOT, Toffoli}` + mid-circuit measurement/reset/local
classical-control channel set (classical control flow does not read mid-circuit measurement
outcomes; `QuantumStep.qop` leaves classical registers and memory unchanged), within
`c * t n + c` total steps and `c * s n + c` combined classical written words and active qubits,
at every word size `w ≥ logWidth k n`. -/
@[expose, nolint defsWithUnderscore] def BQTISP_RAM (B : Basis) (enc : α ↪ List Bool)
    (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c k, 0 < k ∧ ∃ (r : ℕ) (p : QuantumProgram B r),
    BQRAMDecidesInTimeAndSpace p (fun _ a => (enc a).map Bool.toNat) A
      (fun a _ => c * t (enc a).length + c)
      (fun a _ => c * s (enc a).length + c)
      (fun a w => logWidth k (enc a).length ≤ w) ∧
    InputAdmissible (fun _ a => (enc a).map Bool.toNat)
      (fun a w => logWidth k (enc a).length ≤ w)}

/-! ### Monotonicity and basic inclusions -/

private theorem affine_bound_step {c C x y : ℕ} (h : x ≤ C * y + C) :
    c * x + c ≤ (c * C + c) * y + (c * C + c) := by
  nlinarith

/-- `PrTISP_RAM` is monotone in both time and space up to affine scaling. -/
theorem PrTISP_RAM_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    PrTISP_RAM B enc t₁ s₁ ⊆ PrTISP_RAM B enc t₂ s₂ := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c * C + c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨W, hhalt, hW, hcard, hiff⟩ := hp a w hw hfit
  have htle := affine_bound_step (c := c) (ht (enc a).length)
  exact ⟨W, hhalt.mono htle, hW.of_randHaltsWithin hhalt htle,
    hcard.trans (affine_bound_step (hs _)),
    by rwa [randAcceptProb_eq_of_randHaltsWithin hhalt htle]⟩

/-- `PrTISP_RAM` is monotone in `t` and `s`. -/
theorem PrTISP_RAM_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ} (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    PrTISP_RAM B enc t₁ s₁ ⊆ PrTISP_RAM B enc t₂ s₂ :=
  PrTISP_RAM_mono_of_le_mul_add (C := 1) (fun n => by linarith [ht n]) (fun n => by linarith [hs n])

/-- `BQTISP_RAM` is monotone in both time and space up to affine scaling. -/
theorem BQTISP_RAM_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    BQTISP_RAM B enc t₁ s₁ ⊆ BQTISP_RAM B enc t₂ s₂ := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c * C + c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨q, n, W, ops, hq, hex, hn, hcard, hyes, hno⟩ := hp a w hw hfit
  exact ⟨q, n, W, ops, hq, hex, hn.trans (affine_bound_step (ht _)),
    hcard.trans (affine_bound_step (hs _)), hyes, hno⟩

/-- `BQTISP_RAM` is monotone in `t` and `s`. -/
theorem BQTISP_RAM_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ} (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    BQTISP_RAM B enc t₁ s₁ ⊆ BQTISP_RAM B enc t₂ s₂ :=
  BQTISP_RAM_mono_of_le_mul_add (C := 1) (fun n => by linarith [ht n]) (fun n => by linarith [hs n])

/-- **Canonical deterministic random-access time–space (`RAMTISP`) embeds into `PrTISP_RAM`** with
identical bounds: every deterministic halting run lifts unconditionally to `runRand` with acceptance
probability `1` on members and `0` on non-members. -/
theorem RAMTISP_subset_PrTISP_RAM {t s : ℕ → ℕ} :
    RAMTISP B enc t s ⊆ PrTISP_RAM B enc t s := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, _, W, ⟨_, _, hrun, hhalt, rfl⟩, hn, hcard, -, hiff⟩ := hp a w hw hfit
  obtain ⟨hrh, hW, hacc⟩ := hrun.toRand_of_halt hhalt hn
  exact ⟨W, hrh.mono hn, hW, hcard, hiff.symm.trans hacc.symm⟩

/-! ### Deterministic-to-quantum embedding (`RAMTISP ⊆ BQTISP_RAM`) -/

section DetToQuantum

private def liftOpQ (o : Op B r) : Op B (r + 1) :=
  match o with
  | .const d v => .const d.castSucc v
  | .copy d s => .copy d.castSucc s.castSucc
  | .alu f d args => .alu f d.castSucc (fun k => (args k).castSucc)
  | .load d a => .load d.castSucc a.castSucc
  | .store a s => .store a.castSucc s.castSucc

private def liftCondQ (c : Cond r) : Cond (r + 1) :=
  match c with
  | .eq i j => .eq i.castSucc j.castSucc
  | .lt i j => .lt i.castSucc j.castSucc

private def detToQInstr (base : ℕ) : Instr B r → QuantumInstr B (r + 1)
  | .op o => .op (liftOpQ o)
  | .jump k => .jump k
  | .branch c k => .branch (liftCondQ c) k
  | .halt i => .jump (base + 4 * i.val)
  | .rand _ _ => .halt

private def detHaltGadget (base : ℕ) (i : Fin r) : QuantumProgram B (r + 1) :=
  [ .op (.const (Fin.last r) 0),
    .branch (.eq i.castSucc (Fin.last r)) (base + 4 * i.val + 3),
    .qop (.not (Fin.last r)),
    .halt ]

private def compileDetToQuantum (p : Program B r) : QuantumProgram B (r + 1) :=
  p.map (detToQInstr p.length) ++ (List.finRange r).flatMap (detHaltGadget p.length)

private def liftDataQ (d : Data r) (extra : ℕ) : Data (r + 1) :=
  ⟨Fin.snoc d.regs extra, d.mem⟩

private def liftStateQ (s : State r) (extra : ℕ) : State (r + 1) :=
  ⟨s.pc, liftDataQ s.data extra⟩

private theorem eval_liftOpQ {w : ℕ} {o : Op B r} {x y : Data r} {extra : ℕ}
    (h : o.eval w x = some y) :
    (liftOpQ o).eval w (liftDataQ x extra) = some (liftDataQ y extra) := by
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    simp [liftOpQ, Op.eval, Data.put_of_fits hv, Data.set, liftDataQ]
  | alu f d args =>
    obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp h
    exact Op.eval_alu_eq_some.mpr ⟨v, by simpa [Function.comp_def, liftDataQ] using hv, hfit,
      by simp [Data.set, liftDataQ]⟩
  | copy _ _ | load _ _ | store _ _ =>
    cases h
    simp [liftOpQ, Op.eval, Data.set, Data.write, liftDataQ]

private theorem probes_liftOpQ (o : Op B r) (x : Data r) (extra : ℕ) :
    Probe.writes ((liftOpQ o).probes (liftDataQ x extra)) = Probe.writes (o.probes x) := by
  cases o <;> simp [liftOpQ, Op.probes, Probe.writes, liftDataQ]

private theorem holds_liftCondQ {c : Cond r} {x : Data r} {extra : ℕ} :
    (liftCondQ c).Holds (liftDataQ x extra) ↔ c.Holds x := by
  cases c <;> simp [liftCondQ, Cond.Holds, liftDataQ]

private theorem compileDetToQuantum_getElem?_lt (p : Program B r) {pc : ℕ} (hpc : pc < p.length) :
    (compileDetToQuantum p)[pc]? = (p[pc]?).map (detToQInstr p.length) := by
  rw [compileDetToQuantum, List.getElem?_append_left (by simp [hpc]), List.getElem?_map]

private theorem compileDetToQuantum_gadget (p : Program B r) (i : Fin r) {off : ℕ}
    (hoff : off < 4) :
    (compileDetToQuantum p)[p.length + 4 * i.val + off]? = (detHaltGadget p.length i)[off]? := by
  have hflat : ∀ (L : List (Fin r)) (idx : ℕ), L[idx]? = some i →
      (L.flatMap (detHaltGadget (B := B) p.length))[4 * idx + off]? =
        (detHaltGadget (B := B) p.length i)[off]? := by
    intro L
    induction L with
    | nil => exact fun _ h => by simp at h
    | cons _ _ ih =>
      rintro (_ | idx) h
      · obtain rfl := Option.some.inj (by simpa using h)
        rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
          List.getElem?_append_left (by simp [detHaltGadget, hoff])]
      · rw [List.flatMap_cons, List.getElem?_append_right (by simp [detHaltGadget]; omega)]
        simpa [detHaltGadget, show 4 * (idx + 1) + off - 4 = 4 * idx + off by omega] using
          ih idx (by simpa using h)
  rw [compileDetToQuantum, List.getElem?_append_right (by simp; omega)]
  simpa [show p.length + 4 * i.val + off - p.length = 4 * i.val + off by omega] using
    hflat (List.finRange r) i.val (by simp [i.isLt])

private theorem detRuns_to_quantumRuns {w m : ℕ} {p : Program B r} {W : Finset ℕ}
    {s t : State r} {extra : ℕ} (hrun : RunsInWriteSet w p W s t m) :
    QuantumRunsInSpace w 1 (compileDetToQuantum p) W (liftStateQ s extra)
      (liftStateQ t extra) [] m := by
  induction hrun with
  | refl => exact .refl _
  | @tail u v k _ hstep hW0 ih =>
    suffices QuantumStep w 1 (compileDetToQuantum p) W (liftStateQ u extra)
        (liftStateQ v extra) none by
      simpa using QuantumRunsInSpace.tail ih this
    rcases hp : p[u.pc]? with _ | ins
    · simp [Next, step, hp] at hstep
    have hcomp : (compileDetToQuantum p)[u.pc]? = some (detToQInstr p.length ins) := by
      simpa [hp] using compileDetToQuantum_getElem?_lt p (List.getElem?_eq_some_iff.mp hp).1
    simp only [Next, step, hp] at hstep
    cases ins with
    | op o =>
      rcases ho : o.eval w u.data with _ | d
      · simp [ho] at hstep
      simp only [ho, Outcome.next.injEq] at hstep
      exact hstep ▸ .op hcomp (eval_liftOpQ ho)
        (by simpa [liftStateQ, probes_liftOpQ, probes, hp] using hW0)
    | jump _ => exact Outcome.next.inj hstep ▸ .jump hcomp
    | branch _ _ =>
      obtain rfl := Outcome.next.inj hstep
      simpa only [liftStateQ, holds_liftCondQ] using
        QuantumStep.branch (w := w) (q := 1) (W := W) (s := liftStateQ u extra) hcomp
    | halt _ | rand _ _ => simp at hstep

/-- **Canonical deterministic random-access time–space (`RAMTISP`) embeds into `BQTISP_RAM`**: any
deterministic word-RAM decider compiles to a `1`-qubit quantum word-RAM program accepting with
probability `1` on members and `0` on non-members, adding at most `4` steps and `1` qubit. -/
theorem RAMTISP_subset_BQTISP_RAM {t s : ℕ → ℕ} :
    RAMTISP B enc t s ⊆ BQTISP_RAM B enc t s := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c + 5, k, hk, r + 1, compileDetToQuantum p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, _, W, ⟨t_end, m, hrun, hhalt, rfl⟩, hn, hcard, hv, hiff⟩ := hp a w hw hfit
  obtain ⟨i, hpc, rfl⟩ := step_eq_halt hhalt
  have hinit : liftStateQ (State.init ((enc a).map Bool.toNat) : State r) 0 =
      State.init ((enc a).map Bool.toNat) := by
    ext j <;> simp [liftStateQ, liftDataQ, State.init, Data.init, Fin.snoc]
  let base := p.length + 4 * i.val
  let d₂ : Data (r + 1) := (liftDataQ t_end.data 0).set (Fin.last r) 0
  have hr₂ := (hinit ▸ detRuns_to_quantumRuns hrun).tail
    (QuantumStep.jump (by
      simpa [hpc, detToQInstr, liftStateQ] using
        compileDetToQuantum_getElem?_lt p (List.getElem?_eq_some_iff.mp hpc).1))
    |>.tail (QuantumStep.op (d' := d₂)
      (by simpa [detHaltGadget] using compileDetToQuantum_gadget p i (off := 0) (by omega))
      (by simp [Op.eval, Data.put_of_fits (fits_zero w), d₂, liftStateQ])
      (by simp [Op.probes, Probe.writes]))
  have hbr := QuantumStep.branch (w := w) (q := 1) (W := W) (s := ⟨base + 1, d₂⟩)
    (c := .eq i.castSucc (Fin.last r)) (target := base + 3)
    (compileDetToQuantum_gadget p i (off := 1) (by omega))
  have hg3 : (compileDetToQuantum p)[base + 3]? = some .halt :=
    compileDetToQuantum_gadget p i (off := 3) (by omega)
  have hregs : d₂.regs i.castSucc = t_end.data.regs i ∧ d₂.regs (Fin.last r) = 0 := by
    simp [d₂, Data.set, liftDataQ]
  dsimp only at hn hcard ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with hv0 | hv1
  · simp only [Cond.Holds, hregs.1, hregs.2, hv0, ↓reduceIte] at hbr
    refine ⟨1, m + 4, W, [], Nat.one_pos,
      ⟨⟨base + 3, d₂⟩, m + 3, by simpa using hr₂.tail hbr, hg3, rfl⟩,
      by nlinarith, by nlinarith, fun ha => absurd (hiff.mpr ha) (by omega),
      fun _ => by rw [ChannelOp.acceptProb_one_nil]; norm_num⟩
  · simp only [Cond.Holds, hregs.1, hregs.2, hv1, one_ne_zero, ↓reduceIte] at hbr
    have hqop : QuantumStep w 1 (compileDetToQuantum p) W ⟨base + 2, d₂⟩ ⟨base + 3, d₂⟩
        (some (.not 0)) := by
      simpa [QuantumRegOp.resolve, hregs.2] using QuantumStep.qop (w := w) (q := 1) (W := W)
        (s := ⟨base + 2, d₂⟩) (compileDetToQuantum_gadget p i (off := 2) (by omega))
        (by simp [QuantumRegOp.resolve, hregs.2, ChannelOp.WellFormed])
    refine ⟨1, m + 5, W, [.not 0], Nat.one_pos,
      ⟨⟨base + 3, d₂⟩, m + 4, by simpa using (hr₂.tail hbr).tail hqop, hg3, rfl⟩,
      by nlinarith, by nlinarith,
      fun _ => by rw [ChannelOp.acceptProb_one_not]; norm_num,
      fun ha => absurd (hiff.mp hv1) ha⟩

end DetToQuantum

end Cslib.Complexity
