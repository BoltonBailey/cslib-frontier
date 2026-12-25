/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Complexity.Classes.QIP.QMA
import CslibFrontier.Computability.Complexity.Classes.QMIP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontierTests.QMA

/-! Quantum interactive proofs: fixed-instance verifier-private output qubit boundary checks, a
direct one-message verifier where acceptance depends on the prover's action, languages in `QIP`
via `QMA ⊆ QIP`, the interactive verifier of a `QMA` verifier on the empty input (where qubit `0`
is a witness qubit) and on a no-instance against provers with arbitrary finite private workspace,
and two-prover `QMIP` wire indexing, two-prover exchange, and `QIP ⊆ QMIP`. -/

namespace CslibFrontierTests.QuantumInteractiveProofs

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open CslibFrontierTests.BQP CslibFrontierTests.QMA

/-! ### Direct one-message interaction -/

/-- On empty input there is one verifier qubit and one message qubit. The final turn
copies the returned message bit to the verifier's output qubit. -/
private abbrev verifier : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := 1
  exchangeTurns _ := [[]]
  finalTurn _ := [⟨false, ⟨false, 0, [1]⟩⟩]
  computableInPolyTime_privateWidth := .unary_succ
  computableInPolyTime_messageWidth := .const 1
  computableInPolyTime_exchangeTurns := .const _
  computableInPolyTime_finalTurn := .const _
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed n gs hgs g hg := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl
    · simp at hg
    · simp only [List.mem_singleton] at hg
      subst g
      simp [PhaseGateCode.WellFormed, GateCode.WellFormed]

private theorem interaction_flip :
    verifier.interaction 0 (p := 0) (fun _ => Gate.not) =
      Circuit.ofCodes 2 [⟨false, 1, []⟩, ⟨false, 0, [1]⟩] := by
  have hV : verifier.verifierWires 0 0 = Function.Embedding.refl (Fin 2) := by
    ext i
    rfl
  change [⟨1, Gate.not, verifier.proverWires 0 0⟩] ++
    (Circuit.ofPhaseCodes 2 [⟨false, ⟨false, 0, [1]⟩⟩]).mapWires
      (verifier.verifierWires 0 0) = _
  rw [hV]
  have hP : verifier.proverWires 0 0 =
      (⟨![1], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 2) := by
    ext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim i 0
    subst i
    rfl
  rw [hP]
  simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, Circuit.ofCodes,
    GateCode.toPlacedGate?, Circuit.mapWires, PlacedGate.mapWires]

/-- The prover can send a one, which the verifier reads on its final turn. -/
example : verifier.acceptProb [] (p := 0) (fun _ => Gate.not) = 1 := by
  have hclass : GateCode.IsClassical 2 [⟨false, 1, []⟩, ⟨false, 0, [1]⟩] := by
    simp [GateCode.IsClassical, GateCode.WellFormed]
  rw [UniformInteractiveVerifier.acceptProb_eq_measureProb]
  change measureProb ((verifier.interaction 0 (p := 0) (fun _ => Gate.not)).run
    (inputState 2 [])) (accepting 2) = 1
  rw [interaction_flip, Circuit.run_ofCodes hclass, measureProb_ket]
  have hmem : GateCode.classicalRun [⟨false, 1, []⟩, ⟨false, 0, [1]⟩] (inputState 2 [])
      ∈ accepting 2 := by
    rw [mem_accepting (by decide)]
    decide
  simp only [hmem, ↓reduceIte]

/-- Sending the unchanged zero message is rejected with certainty. -/
example : verifier.acceptProb [] (p := 0) (fun _ => 1) = 0 := by
  have hV : verifier.verifierWires 0 0 = Function.Embedding.refl (Fin 2) := by
    ext i; rfl
  have hinter : verifier.interaction 0 (p := 0) (fun _ => 1) =
      ⟨1, 1, verifier.proverWires 0 0⟩ :: Circuit.ofCodes 2 [⟨false, 0, [1]⟩] := by
    change [⟨1, 1, verifier.proverWires 0 0⟩] ++
      (Circuit.ofPhaseCodes 2 [⟨false, ⟨false, 0, [1]⟩⟩]).mapWires
        (verifier.verifierWires 0 0) = _
    rw [hV]
    simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, Circuit.ofCodes,
      GateCode.toPlacedGate?, Circuit.mapWires, PlacedGate.mapWires]
  have hclass : GateCode.IsClassical 2 [⟨false, 0, [1]⟩] := by
    simp [GateCode.IsClassical, GateCode.WellFormed]
  have hone : (⟨1, 1, verifier.proverWires 0 0⟩ : PlacedGate 2).eval (ket (inputState 2 [])) =
      ket (inputState 2 []) := by
    simp [PlacedGate.eval, PlacedGate.matrix]
  rw [UniformInteractiveVerifier.acceptProb_eq_measureProb]
  change measureProb ((verifier.interaction 0 (p := 0) (fun _ => 1)).run
    (inputState 2 [])) (accepting 2) = 0
  rw [hinter, Circuit.run, Circuit.eval_cons, hone, Circuit.eval_ofCodes_ket hclass,
    measureProb_ket]
  have hnot : GateCode.classicalRun [⟨false, 0, [1]⟩] (inputState 2 []) ∉ accepting 2 := by
    rw [mem_accepting (by decide)]
    decide
  simp only [hnot, ↓reduceIte]

/-- `interactionAcceptProb` measures the verifier's private qubit, not the shared message register:
with one private and one message qubit and empty circuits, a `true` message bit alone is rejected
and a `true` private bit is accepted. -/
example :
    interactionAcceptProb 1 1 Nat.one_pos [] [] (p := 0) (fun i => decide (i.val = 1))
      Fin.elim0 = 0 ∧
    interactionAcceptProb 1 1 Nat.one_pos [] [] (p := 0) (fun i => decide (i.val = 0))
      Fin.elim0 = 1 := by
  constructor <;>
  · rw [interactionAcceptProb_eq_accepting]
    change measureProb (Circuit.eval [] (ket _)) _ = _
    rw [Circuit.eval_nil, measureProb_ket]
    simp [mem_accepting]

/-! ### `QMA ⊆ QIP` and boundary witnesses -/

-- A language whose empty word is a member only through the prover's message.
example : HeadOrEmpty ∈ QIP encBits := QMA_subset_QIP headOrEmpty_mem_QMA

-- `BQP ⊆ QIP`, through `BQP ⊆ QMA`: the prover's message is empty.
example : FirstBit ∈ QIP encBits := QMA_subset_QIP (BQP_subset_QMA firstBit_mem_BQP)

/-- The interactive verifier of `readWitness`: one message qubit, measured by the verifier. -/
private abbrev readMessage : UniformInteractiveVerifier := .ofVerifierFamily readWitness

-- On the empty input the witness qubit of `readWitness` is its qubit `0`. The interactive verifier
-- receives it as its message qubit and swaps it back: a prover without private qubits that sends
-- `|1⟩` is accepted with certainty.
example : ∃ strategy : readMessage.Strategy 0 0, readMessage.acceptProb [] strategy = 1 := by
  obtain ⟨strategy, h⟩ := UniformInteractiveVerifier.exists_strategy_ofVerifierFamily
    readWitness [] (ket fun _ => true) (norm_ket _)
  refine ⟨strategy, h.trans ?_⟩
  rw [acceptProb_readWitness_ket]
  rfl

-- Soundness quantifies over the prover's private register: on the word `0`, which is not in
-- `HeadOrEmpty`, no prover is accepted, with any number `p` of private qubits.
example (p : ℕ) (strategy : readMessage.Strategy 1 p) :
    readMessage.acceptProb [false] strategy = 0 :=
  le_antisymm
    (UniformInteractiveVerifier.acceptProb_ofVerifierFamily_le readWitness [false]
      (fun ψ _ => le_of_eq (UniformVerifierFamily.acceptProb_eq_zero_of_forall_ket _ _
        (fun z => by rw [acceptProb_readWitness_ket]; rfl) ψ)) strategy)
    (UniformInteractiveVerifier.acceptProb_nonneg _ _ _)

/-! ### Multiprover wire layout, two-prover exchange, and `QIP ⊆ QMIP` -/

/-- A two-prover verifier with one message qubit per prover and one exchange turn; the final turn
applies a Toffoli gate controlled on both provers' message qubits targeting verifier qubit `0`. -/
private abbrev twoProvers : UniformMultiproverVerifier where
  privateWidth n := n + 1
  messageWidth _ := 2
  exchangeTurns _ := [[]]
  finalTurn _ := [⟨false, ⟨false, 0, [1, 2]⟩⟩]
  computableInPolyTime_privateWidth := .unary_succ
  computableInPolyTime_messageWidth := .const 2
  computableInPolyTime_exchangeTurns := .const _
  computableInPolyTime_finalTurn := .const _
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed n gs hgs g hg := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with rfl | rfl
    · simp at hg
    · simp only [List.mem_singleton] at hg
      subst g
      simp [PhaseGateCode.WellFormed, GateCode.WellFormed]
  proverCount _ := 2
  messagePerProver _ := 1
  computableInPolyTime_proverCount := .const 2
  computableInPolyTime_messagePerProver := .const 1
  proverCount_pos _ := by decide
  messageWidth_eq _ := rfl

/-- The two local registers have interleaved message and private indices in the joint register. -/
example : (twoProvers.proverWires 0 1 0 0 : Fin 5) = 1 ∧
    twoProvers.proverWires 0 1 0 1 = 3 ∧
    twoProvers.proverWires 0 1 1 0 = 2 ∧
    twoProvers.proverWires 0 1 1 1 = 4 := by decide

/-- Both provers flipping their message qubits triggers the final Toffoli gate and is accepted. -/
example : twoProvers.acceptProb [] (p := 0) (ket fun _ => false) (fun _ _ => Gate.not) = 1 := by
  have hV : twoProvers.verifierWires 0 0 = Function.Embedding.refl (Fin 3) := by
    ext i
    rfl
  have hP0 : twoProvers.proverWires 0 0 0 =
      (⟨![1], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 3) := by
    ext i
    fin_cases i
    rfl
  have hP1 : twoProvers.proverWires 0 0 1 =
      (⟨![2], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 3) := by
    ext i
    fin_cases i
    rfl
  have hinter : twoProvers.interaction 0 (p := 0) (fun _ _ => Gate.not) =
      Circuit.ofCodes 3 [⟨false, 1, []⟩, ⟨false, 2, []⟩, ⟨false, 0, [1, 2]⟩] := by
    change [⟨1, Gate.not, twoProvers.proverWires 0 0 0⟩,
        ⟨1, Gate.not, twoProvers.proverWires 0 0 1⟩] ++
      (Circuit.ofPhaseCodes 3 [⟨false, ⟨false, 0, [1, 2]⟩⟩]).mapWires
        (twoProvers.verifierWires 0 0) = _
    rw [hV, hP0, hP1]
    simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, Circuit.ofCodes,
      GateCode.toPlacedGate?, Circuit.mapWires, PlacedGate.mapWires]
  have hinit : embedState (Fin.natAddEmb 3) (inputState 3 []) (ket fun _ : Fin 0 => false) =
      ket (inputState 3 []) := by
    rw [embedState_ket]
    congr 1
  have hclass : GateCode.IsClassical 3 [⟨false, 1, []⟩, ⟨false, 2, []⟩, ⟨false, 0, [1, 2]⟩] := by
    simp [GateCode.IsClassical, GateCode.WellFormed]
  change measureProb ((twoProvers.interaction 0 (p := 0) (fun _ _ => Gate.not)).eval
    (embedState (Fin.natAddEmb 3) (inputState 3 []) (ket fun _ : Fin 0 => false)))
    (accepting 3) = 1
  rw [hinter, hinit, ← Circuit.run, Circuit.run_ofCodes hclass, measureProb_ket]
  have hmem : GateCode.classicalRun [⟨false, 1, []⟩, ⟨false, 2, []⟩, ⟨false, 0, [1, 2]⟩]
      (inputState 3 []) ∈ accepting 3 := by
    rw [mem_accepting (by decide)]
    decide
  simp only [hmem, ↓reduceIte]

-- `QIP ⊆ QMIP`, yielding a witness language in `QMIP`.
example : HeadOrEmpty ∈ QMIP encBits := QIP_subset_QMIP (QMA_subset_QIP headOrEmpty_mem_QMA)

end CslibFrontierTests.QuantumInteractiveProofs
