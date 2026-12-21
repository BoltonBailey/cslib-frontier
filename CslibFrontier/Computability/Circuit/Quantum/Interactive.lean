/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar

/-!
# Uniform quantum interactions

A verifier has a private register and a message register. A prover has its own private
register. An exchange applies a verifier circuit on the verifier's two registers, then
an arbitrary prover unitary on the message and the prover's own register. A final
verifier circuit decides by measuring the first verifier qubit. All registers begin
in the zero state except for the instance bits, placed in the verifier's private register.

This is the unitary presentation of [Watrous2008, §VI.1]. Prover operations can be
purified by retaining the extra qubits in its private register. The register width is
an unrestricted finite number, and a prover strategy can depend on the instance. A
prover-first protocol uses an empty initial verifier turn. Padding the message and
private registers gives fixed widths across turns for each input length. The verifier
keeps any workspace needed to implement its operations as unitary circuits.

The verifier's circuits are written in the gate codes `Cslib.Quantum.PhaseGateCode`: the
Hadamard gate, the classical reversible gates NOT, CNOT and Toffoli, and the phase gate
`diag(1, i)` with at most one control. These include the unitary gates of the universal set of
[Watrous2008, §III.2] (Toffoli, Hadamard and phase-shift gates). Its ancillary gates are private
qubits that start in the zero state, and its erasure gates are qubits that the verifier keeps
(the unitary purification of [Watrous2008, §III.3]).

## Main definitions

* `Cslib.Quantum.UniformInteractiveVerifier`: polynomial-time generation of a verifier's
  register widths and sequence of circuits.
* `Cslib.Quantum.UniformInteractiveVerifier.interaction`: alternating verifier and prover
  operations on the joint registers.
* `Cslib.Quantum.UniformInteractiveVerifier.acceptProb`: the probability that the verifier
  accepts against a prover strategy.

## Main results

* `Cslib.Quantum.exists_gate_prep`: every unit `p`-qubit state can be prepared from `|0⟩` by a
  `p`-qubit gate.
* `Cslib.Quantum.measureProb_unitaryEquiv_place_of_agreeOff`: a gate acting on wires `e`
  preserves the measurement probability of any event depending only on wires off `e`.

Embedding a `QMA` verifier family as a one-message prover-first interactive verifier is
`Cslib.Quantum.UniformInteractiveVerifier.ofVerifierFamily` in
`CslibFrontier/Computability/Complexity/Classes/QIP/QMA.lean`.
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM
open Cslib.ForMathlib.Matrix (exists_unitary_extension)

/-- Uniform verifier: widths and all circuit turns are computed in polynomial time from the
unary input length, so the number of turns is polynomially bounded. Qubit zero belongs to the
verifier's private register. -/
structure UniformInteractiveVerifier where
  /-- Verifier-private qubits, including the instance and any ancillas. -/
  privateWidth : ℕ → ℕ
  /-- Qubits exchanged between the parties on every turn. -/
  messageWidth : ℕ → ℕ
  /-- The verifier turns that are each followed by a prover response, in order. -/
  exchangeTurns : ℕ → List (List PhaseGateCode)
  /-- The final verifier turn, after the last prover response. -/
  finalTurn : ℕ → List PhaseGateCode
  computableInPolyTime_privateWidth : ComputableInPolyTime privateWidth encUnary encUnary
  computableInPolyTime_messageWidth : ComputableInPolyTime messageWidth encUnary encUnary
  computableInPolyTime_exchangeTurns :
    ComputableInPolyTime exchangeTurns encUnary (encList (encList encPhaseGateCode))
  computableInPolyTime_finalTurn :
    ComputableInPolyTime finalTurn encUnary (encList encPhaseGateCode)
  le_privateWidth : ∀ n, n ≤ privateWidth n
  privateWidth_pos : ∀ n, 0 < privateWidth n
  wellFormed : ∀ n, ∀ gates ∈ exchangeTurns n ++ [finalTurn n],
    ∀ g ∈ gates, g.WellFormed (privateWidth n + messageWidth n)

namespace UniformInteractiveVerifier

variable (V : UniformInteractiveVerifier)

/-- A prover's strategy consists of a unitary for each response, acting only on the message
and its own `p` qubits. -/
abbrev Strategy (n p : ℕ) := Fin (V.exchangeTurns n).length → Gate (V.messageWidth n + p)

/-- Verifier-private and message qubits are the initial block of the joint register. -/
@[expose] def verifierWires (n p : ℕ) :
    Fin (V.privateWidth n + V.messageWidth n) ↪ Fin (V.privateWidth n + V.messageWidth n + p) :=
  Fin.castAddEmb p

/-- Message and prover-private qubits are the final block of the joint register. -/
@[expose] def proverWires (n p : ℕ) :
    Fin (V.messageWidth n + p) ↪ Fin (V.privateWidth n + V.messageWidth n + p) :=
  blockEmb (V.privateWidth n) (Nat.add_assoc _ _ _).ge

/-- Execute the protocol using one shared message register. Each earlier verifier circuit
is followed by the corresponding prover response; the final verifier circuit comes last. -/
@[expose] noncomputable def interaction (n : ℕ) {p : ℕ} (strategy : V.Strategy n p) :
    Circuit (V.privateWidth n + V.messageWidth n + p) :=
  let verifierTurn := fun gs => (Circuit.ofPhaseCodes _ gs).mapWires (V.verifierWires n p)
  (List.ofFn fun i : Fin (V.exchangeTurns n).length =>
    verifierTurn (V.exchangeTurns n)[i] ++ [⟨_, strategy i, V.proverWires n p⟩]).flatten ++
    verifierTurn (V.finalTurn n)

/-- Measure the verifier's first private qubit after the interaction. -/
@[expose] noncomputable def acceptProb (x : List Bool) {p : ℕ}
    (strategy : V.Strategy x.length p) : ℝ :=
  measureProb ((V.interaction x.length strategy).run (inputState _ x)) (accepting _)

/-- The measurement has nonnegative probability. -/
theorem acceptProb_nonneg (x : List Bool) {p : ℕ} (strategy : V.Strategy x.length p) :
    0 ≤ V.acceptProb x strategy :=
  measureProb_nonneg _ _

/-- The joint circuit starts in a basis state and preserves its norm. -/
theorem acceptProb_le_one (x : List Bool) {p : ℕ} (strategy : V.Strategy x.length p) :
    V.acceptProb x strategy ≤ 1 := by
  refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
  rw [measureProb_univ, Circuit.norm_run, one_pow]

end UniformInteractiveVerifier

/-- Every unit `p`-qubit state can be prepared from the all-zero basis state by a `p`-qubit gate. -/
theorem exists_gate_prep {p : ℕ} (ψ : Qubits p) (hψ : ‖ψ‖ = 1) :
    ∃ U : Gate p, unitaryEquiv U (ket fun _ => false) = ψ := by
  let M : Matrix (Fin p → Bool) Unit ℂ := fun b _ => ψ.ofLp b
  have hM : M.conjTranspose * M = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    have hterm (b : Fin p → Bool) :
        M.conjTranspose () b * M b () = ((‖ψ.ofLp b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_apply]
      change (starRingEnd ℂ) (ψ.ofLp b) * ψ.ofLp b = _
      rw [RCLike.conj_mul]
      norm_cast
    simp only [hterm, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hψ, one_pow,
      Complex.ofReal_one]
  obtain ⟨U, hU, hcol⟩ :=
    exists_unitary_extension M hM (j := fun _ => fun _ => false) fun _ _ _ => rfl
  refine ⟨⟨U, hU⟩, ?_⟩
  ext b
  simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct] using hcol b ()

/-- Applying a gate on wires `e` preserves the measurement probability of any event `S`
depending only on wires off `e`. -/
theorem measureProb_unitaryEquiv_place_of_agreeOff {p N : ℕ} (e : Fin p ↪ Fin N)
    (U : Gate p) (φ : Qubits N) {S : Finset (Fin N → Bool)}
    (hS : ∀ y x, AgreeOff e y x → (y ∈ S ↔ x ∈ S)) :
    measureProb (unitaryEquiv (place e U) φ) S = measureProb φ S := by
  let proj (ψ : Qubits N) : Qubits N :=
    WithLp.toLp 2 fun y => if y ∈ S then ψ.ofLp y else 0
  have hnorm (ψ : Qubits N) : measureProb ψ S = ‖proj ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, measureProb, ← Finset.univ_inter S,
      ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S <;> simp [proj, hy]
  have hcomm : proj (unitaryEquiv (place e U) φ) = unitaryEquiv (place e U) (proj φ) := by
    ext y
    simp only [proj, unitaryEquiv_apply, Matrix.mulVec, dotProduct, place_apply]
    rw [show (if y ∈ S then _ else (0 : ℂ)) =
        ∑ x, if y ∈ S then
          (if ∀ j, (¬∃ i, e i = j) → y j = x j then
            (U : Matrix _ _ ℂ) (y ∘ e) (x ∘ e) else 0) * φ.ofLp x else 0 from by
          split_ifs <;> simp]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : AgreeOff e y x
    · simp [hS y x h]
    · rw [AgreeOff] at h
      simp [h]
  rw [hnorm, hcomm, LinearIsometryEquiv.norm_map, hnorm]

end Cslib.Quantum
