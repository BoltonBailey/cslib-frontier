/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Defs
public import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Halving
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.PadToThree
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.UnitaryHelpers

/-!
# Single-Instance Finite-Dimensional QIP Round Reduction

Single-instance finite-dimensional step toward uniform `QIP(3) = QIP` (#12378); this module does
not prove the uniform complexity-class parallelization theorem of [KitaevWatrous2000] Theorem 4 or
[Watrous2008] Theorem 12 over `UniformInteractiveVerifier` / `Cslib.Complexity.QIP`.

For an arbitrary fixed finite-dimensional `m`-message verifier (`1 ≤ m`) with arbitrary unitaries
(no gate set, circuit-size bound, or uniformity), iterated round halving produces a `3`-message
finite-dimensional verifier preserving perfect completeness `1` and bounding soundness
`s` by `1 - (1 - s) / m²`.

## Module layout

* `CslibFrontier/Computability/Complexity/Classes/QIP/Parallelization/Defs.lean`:
  message-count and register-type definitions (`halveMessages`, `HalveVReg`, `HalveMReg`,
  `CompressedRegs`, `CompressedVReg`, `CompressedMReg`) and their typeclass instances.
* `CslibFrontier/Computability/Complexity/Classes/QIP/Parallelization/Halving.lean`:
  single-step round-halving verifier `halveVerifier`, step matrix entries, completeness, and
  soundness.
* `CslibFrontier/Computability/Complexity/Classes/QIP/Parallelization/Internal/`:
  private Layer-A unitary, reindexing, prover-simulation, and Cauchy–Schwarz overlap helpers,
  plus exact `m ∈ {1, 2}`-to-`3` padding verifiers.

## Main definitions

* `Cslib.Quantum.halveMessages`: message count `2 * ((m / 2 + 1) / 2) + 1` after one halving step.
* `Cslib.Quantum.HalveVReg`, `Cslib.Quantum.HalveMReg`: verifier and message registers of the
  halved protocol.
* `Cslib.Quantum.halveVerifier`: single-instance finite-dimensional round-halving step for
  `4 ≤ m`.
* `Cslib.Quantum.CompressedVReg`, `Cslib.Quantum.CompressedMReg`: verifier and message registers
  of the `3`-message compressed protocol.
* `Cslib.Quantum.compressToThreeVerifier`: single-instance finite-dimensional iterated
  round-halving verifier compressing `m` messages (`1 ≤ m`) to `3` messages.

## Main results

* `Cslib.Quantum.halveVerifier_completeness`, `Cslib.Quantum.halveVerifier_soundness`:
  completeness `(1 + c) / 2` and soundness `(1 + √s) / 2` for one finite-dimensional halving step.
* `Cslib.Quantum.kitaevWatrous_m_to_three`: single-instance finite-dimensional `m`-to-`3`
  round-reduction step toward uniform `QIP(3) = QIP` (#12378), preserving perfect completeness `1`
  and bounding soundness by `1 - (1 - s) / m²`.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Parallelization.Internal

section GeneralParallelization

universe u

private theorem halveMessages_lt {m : ℕ} (hm : 4 ≤ m) : halveMessages m < m := by
  unfold halveMessages
  omega

private theorem one_add_sqrt_div_two_le_one_sub_div_four {s : ℝ} (hs0 : 0 ≤ s) :
    (1 + Real.sqrt s) / 2 ≤ 1 - (1 - s) / 4 := by
  have hexp : (1 - Real.sqrt s) ^ 2 = 1 - 2 * Real.sqrt s + s := by
    rw [sub_sq, one_pow, mul_one, Real.sq_sqrt hs0]
  linarith [sq_nonneg (1 - Real.sqrt s), hexp]

private def halvingDepth (m : ℕ) : ℕ :=
  if h : 4 ≤ m then 1 + halvingDepth (halveMessages m) else 0
termination_by m
decreasing_by exact halveMessages_lt h

private theorem halvingDepth_of_lt_four {m : ℕ} (hm : m < 4) : halvingDepth m = 0 := by
  rw [halvingDepth]
  simp [show ¬ (4 ≤ m) by omega]

private theorem halvingDepth_of_ge_four {m : ℕ} (hm : 4 ≤ m) :
    halvingDepth m = 1 + halvingDepth (halveMessages m) := by
  rw [halvingDepth]
  simp [hm]

private theorem two_pow_halvingDepth_le_two_mul_sub :
    ∀ {m : ℕ}, 4 ≤ m → 2 ^ halvingDepth m ≤ 2 * (m / 2 - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      rw [halvingDepth_of_ge_four hm]
      by_cases h4' : 4 ≤ halveMessages m
      · have hih := ih (halveMessages m) (halveMessages_lt hm) h4'
        have hdiv := halveMessages_div_two m
        rw [pow_add, pow_one]
        omega
      · rw [halvingDepth_of_lt_four (by omega)]
        omega

private theorem four_pow_halvingDepth_le_sq {m : ℕ} (hm : 1 ≤ m) : 4 ^ halvingDepth m ≤ m ^ 2 := by
  have h2 : 2 ^ halvingDepth m ≤ m := by
    by_cases h4 : 4 ≤ m
    · have := two_pow_halvingDepth_le_two_mul_sub h4
      omega
    · rw [halvingDepth_of_lt_four (by omega)]
      omega
  rw [show (4 : ℕ) ^ halvingDepth m = (2 ^ halvingDepth m) ^ 2 by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]
  exact Nat.pow_le_pow_left h2 2

private instance {fuel : ℕ} {VReg MReg : Type u} [Fintype VReg] [Fintype MReg] {m : ℕ} :
    Fintype (CompressedRegs fuel VReg MReg m).1 :=
  (compressedRegsInst Fintype @instFintypeProd @instFintypeHalveVReg @instFintypeHalveMReg
    fuel VReg MReg inferInstance inferInstance m).1

private instance {fuel : ℕ} {VReg MReg : Type u} [DecidableEq VReg] [DecidableEq MReg] {m : ℕ} :
    DecidableEq (CompressedRegs fuel VReg MReg m).1 :=
  (compressedRegsInst DecidableEq @instDecidableEqProd @instDecidableEqHalveVReg
    @instDecidableEqHalveMReg fuel VReg MReg inferInstance inferInstance m).1

private instance {fuel : ℕ} {VReg MReg : Type u} [Fintype VReg] [Fintype MReg] {m : ℕ} :
    Fintype (CompressedRegs fuel VReg MReg m).2 :=
  (compressedRegsInst Fintype @instFintypeProd @instFintypeHalveVReg @instFintypeHalveMReg
    fuel VReg MReg inferInstance inferInstance m).2

private instance {fuel : ℕ} {VReg MReg : Type u} [DecidableEq VReg] [DecidableEq MReg] {m : ℕ} :
    DecidableEq (CompressedRegs fuel VReg MReg m).2 :=
  (compressedRegsInst DecidableEq @instDecidableEqProd @instDecidableEqHalveVReg
    @instDecidableEqHalveMReg fuel VReg MReg inferInstance inferInstance m).2

private noncomputable def compressFuel :
    (fuel : ℕ) → {m : ℕ} → {VReg MReg : Type u} →
    [Fintype VReg] → [DecidableEq VReg] → [Fintype MReg] → [DecidableEq MReg] →
    (V : QIPVerifier m VReg MReg) → (1 ≤ m) → (m ≤ fuel) →
    QIPVerifier 3 (CompressedRegs fuel VReg MReg m).1 (CompressedRegs fuel VReg MReg m).2
  | 0, _, _, _, _, _, _, _, _, h1, hle => absurd (h1.trans hle) (by decide)
  | _ + 1, 0, _, _, _, _, _, _, _, h1, _ => absurd h1 (by decide)
  | _ + 1, 1, _, _, _, _, _, _, V, _, _ => padOneToThreeVerifier V
  | _ + 1, 2, _, _, _, _, _, _, V, _, _ => padTwoToThreeVerifier V
  | _ + 1, 3, _, _, _, _, _, _, V, _, _ => V
  | fuel + 1, k + 4, _, _, _, _, _, _, V, _, hle =>
      compressFuel fuel (halveVerifier V (by omega)) (Nat.succ_pos _)
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle))

private theorem compressFuel_heq :
    ∀ (fuel₁ fuel₂ : ℕ) {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (h1 : 1 ≤ m) (hle₁ : m ≤ fuel₁) (hle₂ : m ≤ fuel₂),
      HEq (compressFuel fuel₁ V h1 hle₁) (compressFuel fuel₂ V h1 hle₂)
  | 0, _, _, _, _, _, _, _, _, _, h1, hle₁, _ => absurd (h1.trans hle₁) (by decide)
  | _, 0, _, _, _, _, _, _, _, _, h1, _, hle₂ => absurd (h1.trans hle₂) (by decide)
  | _ + 1, _ + 1, 0, _, _, _, _, _, _, _, h1, _, _ => absurd h1 (by decide)
  | _ + 1, _ + 1, 1, _, _, _, _, _, _, _, _, _, _ => HEq.rfl
  | _ + 1, _ + 1, 2, _, _, _, _, _, _, _, _, _, _ => HEq.rfl
  | _ + 1, _ + 1, 3, _, _, _, _, _, _, _, _, _, _ => HEq.rfl
  | fuel₁ + 1, fuel₂ + 1, k + 4, _, _, _, _, _, _, V, _, hle₁, hle₂ =>
      compressFuel_heq fuel₁ fuel₂ (halveVerifier V (by omega)) (Nat.succ_pos _)
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle₁))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle₂))

private theorem compressFuel_spec :
    ∀ (fuel : ℕ) {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (h1 : 1 ≤ m) (hle : m ≤ fuel),
      ((∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
        ∃ (d' : ℕ) (Q : UnitaryProver (compressFuel fuel V h1 hle) (Fin (d' + 1))),
          Q.acceptProb = 1) ∧
      (qipUnitaryValue V = 1 → qipUnitaryValue (compressFuel fuel V h1 hle) = 1) ∧
      (∀ {s : ℝ}, qipUnitaryValue V ≤ s →
        qipUnitaryValue (compressFuel fuel V h1 hle) ≤ 1 - (1 - s) / (4 ^ halvingDepth m : ℝ))
  | 0, _, _, _, _, _, _, _, _, h1, hle => absurd (h1.trans hle) (by decide)
  | _ + 1, 0, _, _, _, _, _, _, _, h1, _ => absurd h1 (by decide)
  | _ + 1, 1, _, _, _, _, _, _, V, _, _ =>
      ⟨fun ⟨d, P, hP⟩ =>
          let ⟨Q, hQ⟩ := padOneToThreeVerifier_prover_to V P
          ⟨d, Q, hQ.trans hP⟩,
        fun hV => (padOneToThreeVerifier_value V).trans hV,
        fun hV => by
          rw [halvingDepth_of_lt_four (by decide), pow_zero, div_one, sub_sub_cancel]
          exact (padOneToThreeVerifier_value V).le.trans hV⟩
  | _ + 1, 2, _, _, _, _, _, _, V, _, _ =>
      ⟨fun ⟨d, P, hP⟩ =>
          let ⟨Q, hQ⟩ := padTwoToThreeVerifier_prover_to V P
          ⟨d, Q, hQ.trans hP⟩,
        fun hV => (padTwoToThreeVerifier_value V).trans hV,
        fun hV => by
          rw [halvingDepth_of_lt_four (by decide), pow_zero, div_one, sub_sub_cancel]
          exact (padTwoToThreeVerifier_value V).le.trans hV⟩
  | _ + 1, 3, _, _, _, _, _, _, _, _, _ =>
      ⟨id, id, fun hV => by
        rw [halvingDepth_of_lt_four (by decide), pow_zero, div_one, sub_sub_cancel]
        exact hV⟩
  | fuel + 1, k + 4, _, _, _, _, _, _, V, _, hle => by
      obtain ⟨ih_comp, ih_val, ih_snd⟩ := compressFuel_spec fuel (halveVerifier V (by omega))
        (Nat.succ_pos _)
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle))
      refine ⟨fun ⟨d, P, hP⟩ => ?_, fun hV => ?_, fun {s} hV => ?_⟩
      · obtain ⟨Q, hQ⟩ := halveVerifier_completeness V (by omega) P (c := 1) hP.ge
        have hle1 : Q.acceptProb ≤ 1 := acceptProbVec_le_one _ (Q.norm_stateAfter _ _)
        exact ih_comp ⟨d, Q, by linarith⟩
      · apply ih_val
        have hleV : qipUnitaryValue V ≤ 2 * qipUnitaryValue (halveVerifier V (by omega)) - 1 :=
          (qipUnitaryValue_le_iff _).mpr fun d P => by
            obtain ⟨Q, hQ⟩ := halveVerifier_completeness V (by omega) P le_rfl
            linarith [acceptProb_le_qipUnitaryValue (halveVerifier V (by omega)) Q]
        linarith [qipUnitaryValue_le_one (halveVerifier V (by omega))]
      · have hstep := (halveVerifier_soundness V (by omega) hV).trans
          (one_add_sqrt_div_two_le_one_sub_div_four ((qipUnitaryValue_nonneg V).trans hV))
        refine (ih_snd hstep).trans_eq ?_
        rw [halvingDepth_of_ge_four (m := k + 4) (by omega), pow_add, pow_one]
        ring

/-- Single-instance finite-dimensional `m`-to-`3` round-reduction verifier (an iterated-halving
step toward uniform `QIP(3) = QIP` in #12378, distinct from the direct Figure 3 protocol of
[KitaevWatrous2000] §4): for any `1 ≤ m`, reduces a fixed `m`-message verifier to a `3`-message
verifier by iterating `halveVerifier` down to `3` messages (or exact padding for
`m ∈ {1, 2, 3}`). -/
noncomputable def compressToThreeVerifier {m : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) :
    QIPVerifier 3 (CompressedVReg VReg MReg m) (CompressedMReg VReg MReg m) :=
  compressFuel m V hm le_rfl

/-- Initial private state of `compressToThreeVerifier` on a `1`-message verifier. -/
@[simp] theorem compressToThreeVerifier_one_v0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) :
    (compressToThreeVerifier V hm).v0 = V.v0 := by rfl

/-- Initial message state of `compressToThreeVerifier` on a `1`-message verifier. -/
@[simp] theorem compressToThreeVerifier_one_m0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) :
    (compressToThreeVerifier V hm).m0 = V.m0 := by rfl

/-- Accepting set of `compressToThreeVerifier` on a `1`-message verifier. -/
@[simp] theorem compressToThreeVerifier_one_acc {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) :
    (compressToThreeVerifier V hm).acc = V.acc := by rfl

/-- Step unitaries of `compressToThreeVerifier` on a `1`-message verifier: `V.step 0` on step `0`
and identity on step `1`. -/
@[simp] theorem compressToThreeVerifier_one_step {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) (t : Fin 2) :
    (compressToThreeVerifier V hm).step t =
      if t.val = 0 then V.step ⟨0, Nat.succ_pos _⟩ else 1 := by rfl

/-- Initial private state of `compressToThreeVerifier` on a `2`-message verifier. -/
@[simp] theorem compressToThreeVerifier_two_v0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2) :
    (compressToThreeVerifier V hm).v0 = (V.v0, V.m0) :=
  padTwoToThreeVerifier_v0 V

/-- Initial message state of `compressToThreeVerifier` on a `2`-message verifier. -/
@[simp] theorem compressToThreeVerifier_two_m0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2) :
    (compressToThreeVerifier V hm).m0 = V.m0 :=
  padTwoToThreeVerifier_m0 V

/-- Accepting basis states of `compressToThreeVerifier` on a `2`-message verifier ignore the
ancilla register and match `V.acc` on the first coordinate. -/
@[simp] theorem mem_compressToThreeVerifier_two_acc {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2) (v : VReg) (tm : MReg) :
    (v, tm) ∈ (compressToThreeVerifier V hm).acc ↔ v ∈ V.acc :=
  mem_padTwoToThreeVerifier_acc V v tm

/-- Matrix entries of step `0` of `compressToThreeVerifier` on a `2`-message verifier: swaps the
incoming message into the discarded ancilla and applies `V.step 0`. -/
theorem compressToThreeVerifier_two_step_zero_apply {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2)
    (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    ((compressToThreeVerifier V hm).step ⟨0, Nat.succ_pos _⟩ :
        Matrix (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2)
          (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2) ℂ)
      ((v, tm), mm) ((v', tm'), mm') =
    if tm = mm' then (V.step ⟨0, Nat.succ_pos _⟩ : Matrix _ _ ℂ) (v, mm) (v', tm') else 0 :=
  padTwoToThreeVerifier_step_zero_apply V v tm mm v' tm' mm'

/-- Matrix entries of step `1` of `compressToThreeVerifier` on a `2`-message verifier: preserves
the discarded ancilla and applies `V.step 1`. -/
theorem compressToThreeVerifier_two_step_one_apply {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2)
    (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    ((compressToThreeVerifier V hm).step ⟨1, by omega⟩ :
        Matrix (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2)
          (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2) ℂ)
      ((v, tm), mm) ((v', tm'), mm') =
    if tm = tm' then (V.step ⟨1, by omega⟩ : Matrix _ _ ℂ) (v, mm) (v', mm') else 0 :=
  padTwoToThreeVerifier_step_one_apply V v tm mm v' tm' mm'

/-- On a `3`-message verifier, `compressToThreeVerifier` is the identity. -/
@[simp] theorem compressToThreeVerifier_three {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 3 VReg MReg) (hm : 1 ≤ 3) :
    compressToThreeVerifier V hm = V := by rfl

private theorem compressedRegs_eq :
    ∀ (fuel₁ fuel₂ : ℕ) (VReg MReg : Type u) {m : ℕ}, m ≤ fuel₁ → m ≤ fuel₂ →
      CompressedRegs fuel₁ VReg MReg m = CompressedRegs fuel₂ VReg MReg m
  | 0, 0, _, _, 0, _, _ => rfl
  | 0, _ + 1, _, _, 0, _, _ => rfl
  | _ + 1, 0, _, _, 0, _, _ => rfl
  | 0, _, _, _, _ + 1, h1, _ => absurd h1 (by omega)
  | _, 0, _, _, _ + 1, _, h2 => absurd h2 (by omega)
  | _ + 1, _ + 1, _, _, 0, _, _ => rfl
  | _ + 1, _ + 1, _, _, 1, _, _ => rfl
  | _ + 1, _ + 1, _, _, 2, _, _ => rfl
  | _ + 1, _ + 1, _, _, 3, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, VReg, MReg, k + 4, h1, h2 =>
      compressedRegs_eq fuel₁ fuel₂ (HalveVReg VReg) (HalveMReg VReg MReg)
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h1))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h2))

private theorem compressedRegs_of_four_le (VReg MReg : Type u) {m : ℕ} (hm : 4 ≤ m) :
    CompressedRegs m VReg MReg m =
      CompressedRegs (halveMessages m) (HalveVReg VReg) (HalveMReg VReg MReg)
        (halveMessages m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact compressedRegs_eq (k + 3) (halveMessages (k + 4)) (HalveVReg VReg) (HalveMReg VReg MReg)
    (Nat.le_of_lt_succ (halveMessages_lt (by omega))) le_rfl

/-- One-step recursion equation for `CompressedVReg` when `4 ≤ m`. -/
theorem CompressedVReg_of_four_le (VReg MReg : Type u) {m : ℕ} (hm : 4 ≤ m) :
    CompressedVReg VReg MReg m =
      CompressedVReg (HalveVReg VReg) (HalveMReg VReg MReg) (halveMessages m) :=
  congrArg Prod.fst (compressedRegs_of_four_le VReg MReg hm)

/-- One-step recursion equation for `CompressedMReg` when `4 ≤ m`. -/
theorem CompressedMReg_of_four_le (VReg MReg : Type u) {m : ℕ} (hm : 4 ≤ m) :
    CompressedMReg VReg MReg m =
      CompressedMReg (HalveVReg VReg) (HalveMReg VReg MReg) (halveMessages m) :=
  congrArg Prod.snd (compressedRegs_of_four_le VReg MReg hm)

/-- One-step recursion equation for `compressToThreeVerifier` when `4 ≤ m`: compressing `V`
equals compressing `halveVerifier V hm` (heterogeneous over the equal register types
`CompressedVReg_of_four_le` / `CompressedMReg_of_four_le`, and directly homogeneous via
`eq_of_heq` at any concrete message count). -/
theorem compressToThreeVerifier_heq_of_four_le {m : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    HEq (compressToThreeVerifier V (by omega))
      (compressToThreeVerifier (halveVerifier V hm) (by unfold halveMessages; omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact compressFuel_heq (k + 3) (halveMessages (k + 4)) (halveVerifier V hm) (Nat.succ_pos _)
    (Nat.le_of_lt_succ (halveMessages_lt (by omega))) le_rfl

/-- Single-instance finite-dimensional `m`-to-`3` round-reduction step toward uniform
`QIP(3) = QIP` (#12378; not the uniform complexity-class theorem of [KitaevWatrous2000] Theorem 4
or [Watrous2008] Theorem 12): every fixed finite-dimensional `m`-message verifier (`1 ≤ m`)
compresses via iterated halving to a `3`-message finite-dimensional verifier preserving perfect
completeness `1` and bounding soundness `s` by `1 - (1 - s) / m²`. -/
theorem kitaevWatrous_m_to_three {m : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) :
    ((∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
      ∃ (d' : ℕ) (Q : UnitaryProver (compressToThreeVerifier V hm) (Fin (d' + 1))),
        Q.acceptProb = 1) ∧
    (qipUnitaryValue V = 1 → qipUnitaryValue (compressToThreeVerifier V hm) = 1) ∧
    (∀ {s : ℝ}, qipUnitaryValue V ≤ s →
      qipUnitaryValue (compressToThreeVerifier V hm) ≤ 1 - (1 - s) / (m : ℝ) ^ 2) := by
  obtain ⟨hcomp, hval, hsnd⟩ := compressFuel_spec m V hm le_rfl
  refine ⟨hcomp, hval, fun {s} hV => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  by_cases hs1 : s ≤ 1
  · have h4le : ((4 ^ halvingDepth m : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast four_pow_halvingDepth_le_sq hm
    have hdiv : (1 - s) / (m : ℝ) ^ 2 ≤ (1 - s) / (4 ^ halvingDepth m : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by simpa using h4le)
    exact (hsnd hV).trans (by linarith)
  · exact (qipUnitaryValue_le_one _).trans (by
      linarith [div_nonpos_of_nonpos_of_nonneg (show 1 - s ≤ 0 by linarith) hm_pos.le])

end GeneralParallelization

end Cslib.Quantum
