/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.UnitaryHelpers

/-!
# Single-Instance Finite-Dimensional Perfect Completeness for QIP Verifiers

Single-instance finite-dimensional step toward `QIP = PSPACE` (`ROADMAP.md`) and uniform
`QIP(m, a, b) ⊆ QIP(3, 1, ε)` (related prior issue #12378, marked not planned on 2026-12-21);
this module does not prove uniform gate compilation over `UniformInteractiveVerifier`, the
uniform complexity-class statement `QIP(3) = QIP`, or `QIP ⊆ PSPACE`. It formalizes, for one
fixed finite-dimensional verifier with arbitrary unitaries, the perfect-completeness step used in
[Watrous2008] §VI.2 Theorem 12, following the `QIP(m, a, b)` model of [KitaevWatrous2000]. The
gadget below is an elementary construction of this file, not a transcription of a specific
construction from either source.

For an `m`-message verifier `V` and a threshold `a ∈ [0, 1]`, `toPerfectCompleteness V a` is an
`(m + 2)`-message verifier on private register `(A, Q, v)` and message register `(d, w, m)`:
it runs `V` on `(v, m)`; after the last step of `V` it XORs `[v ∈ acc] ∧ d` into the flag `A`
(for a prover-supplied qubit `d`) and swaps `v` into the message coordinate `w`; in the final
step it swaps the returned `d` into `Q`, XORs `A` into `Q`, applies the real rotation sending
`√(1 - a) |0⟩ + √a |1⟩` to `|0⟩` on `A`, and accepts iff `A = Q = 0`.

* **Completeness:** a prover accepting `V` with probability `p` and sending
  `d = √(1 - t) |0⟩ + √t |1⟩` makes the two flag branches orthogonal, so it can map them to
  `|0⟩` and `|1⟩` on `d` and is accepted with probability exactly
  `(√(a t p) + √((1 - a)(1 - t p)))²`; for `t p = a` this is `1`.
* **Soundness:** for any prover, the flag `A = 1` has weight `q ≤ qipUnitaryValue V`, and the
  triangle inequality bounds acceptance by `(√(a q) + √((1 - a)(1 - q)))² ≤ 1 - (a - q)²`.

Composing with `compressToThreeVerifier` and `parallelRepeatVerifier` gives a `3`-message
verifier with completeness `1` and soundness `(1 - (a - b)² / (m + 2)²) ^ k`.

## Main definitions

* `Cslib.Quantum.toPerfectCompleteness`: the `(m + 2)`-message perfect-completeness verifier.
* `Cslib.Quantum.padZeroToTwo`: value-preserving padding of `0`-message verifiers to `2` messages.
* `Cslib.Quantum.toThreeMessagePerfect`: `toPerfectCompleteness`, then `compressToThreeVerifier`,
  then `k`-fold `parallelRepeatVerifier`.

## Main results

* `Cslib.Quantum.toPerfectCompleteness_completeness`: exact acceptance
  `(√(a t p) + √((1 - a)(1 - t p)))²` from any prover for `V` (`1 ≤ m`).
* `Cslib.Quantum.toPerfectCompleteness_perfect`,
  `Cslib.Quantum.qipUnitaryValue_toPerfectCompleteness_eq_one`: perfect completeness from
  `a ≤ P.acceptProb` and value `1` from `a ≤ qipUnitaryValue V`.
* `Cslib.Quantum.toPerfectCompleteness_soundness`: value at most
  `(√(a b) + √((1 - a)(1 - b)))² ≤ 1 - (a - b)²` when `qipUnitaryValue V ≤ b ≤ a`.
* `Cslib.Quantum.qipUnitaryValue_padZeroToTwo`: `padZeroToTwo` preserves the value.
* `Cslib.Quantum.toThreeMessagePerfect_completeness`,
  `Cslib.Quantum.toThreeMessagePerfect_soundness`,
  `Cslib.Quantum.toThreeMessagePerfect_amplification`: completeness `1`, soundness
  `(1 - (a - b)² / (m + 2)²) ^ k`, and arbitrarily small soundness for `b < a`.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Parallelization.Internal
open scoped Kronecker InnerProductSpace

section Gadgets

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- A unitary acting as `U₁ ⊗ U₂` along `e` maps reindexed product states factorwise. -/
private theorem unitaryEquiv_reindexVec_prodState (e : α × β ≃ γ) (U : unitaryGroup γ ℂ)
    (U₁ : unitaryGroup α ℂ) (U₂ : unitaryGroup β ℂ)
    (h : ∀ a' b' a b, (U : Matrix γ γ ℂ) (e (a', b')) (e (a, b)) =
      (U₁ : Matrix α α ℂ) a' a * (U₂ : Matrix β β ℂ) b' b)
    (χ : EuclideanSpace ℂ α) (w : EuclideanSpace ℂ β) :
    unitaryEquiv U (reindexVec e (prodState χ w)) =
      reindexVec e (prodState (unitaryEquiv U₁ χ) (unitaryEquiv U₂ w)) := by
  rw [← unitaryEquiv_kronUnitary_prodState,
    reindexVec_unitaryEquiv_eq e (kronUnitary U₁ U₂) U (fun ⟨a', b'⟩ ⟨a, b⟩ => by simp [h])]

private theorem reindexUnitary_reindexUnitary_symm (e : α ≃ β) (U : unitaryGroup β ℂ) :
    reindexUnitary e (reindexUnitary e.symm U) = U :=
  Subtype.ext <| by ext i j; simp

/-- The real symmetric self-inverse rotation `[[√(1 - a), √a], [√a, -√(1 - a)]]`, sending
`√(1 - a) |false⟩ + √a |true⟩` to `|false⟩`. -/
private noncomputable def rotA (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun i j => if i && j then -(Real.sqrt (1 - a) : ℂ)
      else if i || j then (Real.sqrt a : ℂ) else (Real.sqrt (1 - a) : ℂ), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    cases i <;> cases j <;>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Matrix.mul_apply, Fintype.univ_bool,
        conjTranspose_apply, of_apply, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
        or_false, or_true, ↓reduceIte, star_ite, star_neg, RCLike.star_def, Complex.conj_ofReal,
        mul_ite, ite_mul, mul_neg, neg_mul, neg_neg, mem_singleton, not_false_eq_true, sum_insert,
        sum_singleton, ne_eq, one_apply_eq, one_apply_ne] <;>
      first
      | ring1
      | (norm_cast; rw [Real.mul_self_sqrt ha0, Real.mul_self_sqrt (by linarith)]; ring)⟩

end Gadgets

section Construction

variable {m : ℕ} {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg]
  [DecidableEq MReg] {PReg : Type*} [Fintype PReg] [DecidableEq PReg]

variable (VReg MReg) in
/-- `((A, Q, d, w), (v, m)) ↦ ((A, Q, v), (d, w, m))`. -/
private def liftEquiv :
    (Bool × Bool × Bool × VReg) × (VReg × MReg) ≃ (Bool × Bool × VReg) × (Bool × VReg × MReg) where
  toFun := fun ((A, Q, d, w), (v, mm)) => ((A, Q, v), (d, w, mm))
  invFun := fun ((A, Q, v), (d, w, mm)) => ((A, Q, d, w), (v, mm))
  left_inv _ := rfl
  right_inv _ := rfl

variable (VReg MReg) in
/-- `(A, ((Q, v), y)) ↦ ((A, Q, v), y)`. -/
private def flagEquiv :
    Bool × ((Bool × VReg) × (Bool × VReg × MReg)) ≃
      (Bool × Bool × VReg) × (Bool × VReg × MReg) where
  toFun := fun (A, ((Q, v), y)) => ((A, Q, v), y)
  invFun := fun ((A, Q, v), y) => (A, ((Q, v), y))
  left_inv _ := rfl
  right_inv _ := rfl

variable (VReg MReg) in
/-- Step-`m / 2` gadget: XOR `[v ∈ acc] ∧ d` into `A`, then swap `v` with the message copy `w`. -/
private def accSwapEquiv (acc : Finset VReg) :
    (Bool × Bool × VReg) × (Bool × VReg × MReg) ≃ (Bool × Bool × VReg) × (Bool × VReg × MReg) where
  toFun := fun ((A, Q, v), (d, w, mm)) => ((xor A (decide (v ∈ acc) && d), Q, w), (d, v, mm))
  invFun := fun ((A, Q, v), (d, w, mm)) => ((xor A (decide (w ∈ acc) && d), Q, w), (d, v, mm))
  left_inv := fun ((A, Q, v), (d, w, mm)) => by simp
  right_inv := fun ((A, Q, v), (d, w, mm)) => by simp

variable (VReg MReg) in
/-- Final-step permutation: swap `Q` with `d`, then XOR `A` into `Q`. -/
private def finEquiv :
    (Bool × Bool × VReg) × (Bool × VReg × MReg) ≃ (Bool × Bool × VReg) × (Bool × VReg × MReg) where
  toFun := fun ((A, Q, v), (d, w, mm)) => ((A, xor d A, v), (Q, w, mm))
  invFun := fun ((A, x, v), (y, w, mm)) => ((A, y, v), (xor x A, w, mm))
  left_inv := fun ((A, Q, v), (d, w, mm)) => by simp
  right_inv := fun ((A, x, v), (y, w, mm)) => by simp

/-- Lift a unitary on `VReg × MReg` to act on the `(v, m)` coordinates. -/
private noncomputable def liftStep (U : unitaryGroup (VReg × MReg) ℂ) :
    unitaryGroup ((Bool × Bool × VReg) × (Bool × VReg × MReg)) ℂ :=
  reindexUnitary (liftEquiv VReg MReg) (kronUnitary 1 U)

variable (VReg MReg) in
/-- Lift a single-qubit unitary to act on the flag coordinate `A`. -/
private noncomputable def liftFlag (R : unitaryGroup Bool ℂ) :
    unitaryGroup ((Bool × Bool × VReg) × (Bool × VReg × MReg)) ℂ :=
  reindexUnitary (flagEquiv VReg MReg) (kronUnitary R 1)

private theorem liftStep_apply (U : unitaryGroup (VReg × MReg) ℂ)
    (A Q d : Bool) (w v : VReg) (mm : MReg) (A' Q' d' : Bool) (w' v' : VReg) (mm' : MReg) :
    (liftStep U : Matrix _ _ ℂ) ((A, Q, v), (d, w, mm)) ((A', Q', v'), (d', w', mm')) =
      (1 : Matrix (Bool × Bool × Bool × VReg) _ ℂ) (A, Q, d, w) (A', Q', d', w') *
        (U : Matrix _ _ ℂ) (v, mm) (v', mm') :=
  rfl

/-- Single-instance finite-dimensional perfect-completeness verifier: runs `V`, records
`[v ∈ acc] ∧ d` for a prover-supplied qubit `d` in a flag `A`, hands `v` to the prover, and
finally checks that the prover returned `d` to agree with `A` and that `A` rotates back to
`|false⟩` under `rotA a`. -/
noncomputable def toPerfectCompleteness (V : QIPVerifier m VReg MReg) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : QIPVerifier (m + 2) (Bool × Bool × VReg) (Bool × VReg × MReg) where
  v0 := (false, false, V.v0)
  m0 := (false, V.v0, V.m0)
  acc := {false} ×ˢ ({false} ×ˢ univ)
  step t :=
    if h : t.val ≤ m / 2 then
      (if t.val = m / 2 then permUnitary (accSwapEquiv VReg MReg V.acc) else 1) *
        liftStep (V.step ⟨t.val, Nat.lt_succ_of_le h⟩)
    else liftFlag VReg MReg (rotA a ha0 ha1) * permUnitary (finEquiv VReg MReg)

variable {V : QIPVerifier m VReg MReg} {a : ℝ} {ha0 : 0 ≤ a} {ha1 : a ≤ 1}

private theorem toPerfectCompleteness_step_le {t : ℕ} (ht : t ≤ m / 2)
    (ht' : t < (m + 2) / 2 + 1) :
    (toPerfectCompleteness V a ha0 ha1).step ⟨t, ht'⟩ =
      (if t = m / 2 then permUnitary (accSwapEquiv VReg MReg V.acc) else 1) *
        liftStep (V.step ⟨t, Nat.lt_succ_of_le ht⟩) := by
  simp only [toPerfectCompleteness, ht, ↓reduceDIte]

private theorem toPerfectCompleteness_step_last (ht : m / 2 + 1 < (m + 2) / 2 + 1) :
    (toPerfectCompleteness V a ha0 ha1).step ⟨m / 2 + 1, ht⟩ =
      liftFlag VReg MReg (rotA a ha0 ha1) * permUnitary (finEquiv VReg MReg) := by
  simp only [toPerfectCompleteness, show ¬ m / 2 + 1 ≤ m / 2 by omega, ↓reduceDIte]

variable (VReg MReg PReg) in
/-- `((A, Q), ((v, m), ((d, w), p))) ↦ (((A, Q, v), (d, w, m)), p)`. -/
private def absorbEquiv :
    (Bool × Bool) × ((VReg × MReg) × ((Bool × VReg) × PReg)) ≃
      ((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg where
  toFun := fun ((A, Q), ((v, mm), ((d, w), p))) => (((A, Q, v), (d, w, mm)), p)
  invFun := fun (((A, Q, v), (d, w, mm)), p) => ((A, Q), ((v, mm), ((d, w), p)))
  left_inv _ := rfl
  right_inv _ := rfl

variable (VReg MReg PReg) in
/-- `((d, w, m), p) ↦ (m, ((d, w), p))`: the prover absorbs the message coordinates `(d, w)`. -/
private def absorbMsgEquiv : (Bool × VReg × MReg) × PReg ≃ MReg × ((Bool × VReg) × PReg) where
  toFun := fun ((d, w, mm), p) => (mm, ((d, w), p))
  invFun := fun (mm, ((d, w), p)) => ((d, w, mm), p)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Embed a joint state of `V` (with the prover holding `(d, w)`) with flags `A = Q = false`. -/
private noncomputable def embedFlags
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × ((Bool × VReg) × PReg))) :
    EuclideanSpace ℂ (((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg) :=
  reindexVec (absorbEquiv VReg MReg PReg) (prodState (ket (false, false)) ψ)

private theorem unitaryLeft_liftStep_embedFlags (U : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × ((Bool × VReg) × PReg))) :
    unitaryEquiv (unitaryLeft (τ := PReg) (liftStep U)) (embedFlags ψ) =
      embedFlags (unitaryEquiv (unitaryLeft U) ψ) := by
  have h := unitaryEquiv_reindexVec_prodState (absorbEquiv VReg MReg PReg)
    (unitaryLeft (τ := PReg) (liftStep U)) 1 (unitaryLeft U)
    (fun ⟨A', Q'⟩ ⟨⟨v', mm'⟩, ⟨⟨d', w'⟩, p'⟩⟩ ⟨A, Q⟩ ⟨⟨v, mm⟩, ⟨⟨d, w⟩, p⟩⟩ => by
      simp only [absorbEquiv, Equiv.coe_fn_mk, unitaryLeft_apply, liftStep_apply,
        OneMemClass.coe_one, Matrix.one_apply, Prod.mk.injEq]
      by_cases hp : p' = p <;> by_cases hd : d' = d <;> by_cases hw : w' = w <;>
        simp [hp, hd, hw]) (ket (false, false)) ψ
  simpa only [embedFlags, unitaryEquiv_one] using h

private theorem unitaryRight_embedFlags (T : unitaryGroup ((Bool × VReg × MReg) × PReg) ℂ)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × ((Bool × VReg) × PReg))) :
    unitaryEquiv (unitaryRight (ι := Bool × Bool × VReg) T) (embedFlags ψ) =
      embedFlags (unitaryEquiv
        (unitaryRight (ι := VReg) (reindexUnitary (absorbMsgEquiv VReg MReg PReg) T)) ψ) := by
  have h := unitaryEquiv_reindexVec_prodState (absorbEquiv VReg MReg PReg)
    (unitaryRight (ι := Bool × Bool × VReg) T) 1
    (unitaryRight (ι := VReg) (reindexUnitary (absorbMsgEquiv VReg MReg PReg) T))
    (fun ⟨A', Q'⟩ ⟨⟨v', mm'⟩, ⟨⟨d', w'⟩, p'⟩⟩ ⟨A, Q⟩ ⟨⟨v, mm⟩, ⟨⟨d, w⟩, p⟩⟩ => by
      simp only [absorbEquiv, absorbMsgEquiv, Equiv.coe_fn_mk, unitaryRight_apply,
        reindexUnitary_coe, submatrix_apply, Equiv.coe_fn_symm_mk, OneMemClass.coe_one,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hv : v' = v <;> simp [hv]) (ket (false, false)) ψ
  simpa only [embedFlags, unitaryEquiv_one] using h

/-- The prover for `V` obtained from a prover for `toPerfectCompleteness V a` by absorbing the
message coordinates `(d, w)` into its private register and forgetting its final turn. -/
private noncomputable def absorbProver
    (P' : UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg) :
    UnitaryProver V ((Bool × VReg) × PReg) where
  p0 := ((false, V.v0), P'.p0)
  initState := reindexVec (absorbMsgEquiv VReg MReg PReg) P'.initState
  norm_initState := by rw [LinearIsometryEquiv.norm_map, P'.norm_initState]
  turn i := reindexUnitary (absorbMsgEquiv VReg MReg PReg) (P'.turn ⟨i.val, by omega⟩)

/-- Relation between a prover for `toPerfectCompleteness V a` and a prover for `V` holding
`(d, w)`: through step `m / 2` the joint states agree up to `embedFlags` and the gadget. -/
private theorem stateAfter_toPerfectCompleteness
    (P' : UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg)
    (P : UnitaryProver V ((Bool × VReg) × PReg)) (hp0 : P.p0 = ((false, V.v0), P'.p0))
    (hinit : P.initState = reindexVec (absorbMsgEquiv VReg MReg PReg) P'.initState)
    (hturn : ∀ i : Fin (m / 2),
      P.turn i = reindexUnitary (absorbMsgEquiv VReg MReg PReg) (P'.turn ⟨i.val, by omega⟩)) :
    ∀ (t : ℕ) (ht : t ≤ m / 2), P'.stateAfter t (by omega) =
      unitaryEquiv (unitaryLeft (τ := PReg)
        (if t = m / 2 then permUnitary (accSwapEquiv VReg MReg V.acc) else 1))
        (embedFlags (P.stateAfter t ht))
  | 0, ht => by
      have hinitV : P'.initVec = embedFlags P.initVec := by
        have hpar : (m + 2) % 2 = m % 2 := by omega
        ext ⟨⟨⟨A, Q, v⟩, ⟨d, w, mm⟩⟩, p⟩
        unfold UnitaryProver.initVec
        simp only [hpar]
        split_ifs
        · simp only [embedFlags, absorbEquiv, absorbMsgEquiv, hinit, toPerfectCompleteness,
            reindexVec_apply, prodState_apply, ket_apply, Equiv.coe_fn_symm_mk, Equiv.symm_symm,
            Equiv.prodAssoc_apply, Prod.mk.injEq, mul_ite, ite_mul, one_mul, zero_mul, mul_zero]
          split_ifs <;> simp_all
        · simp only [embedFlags, absorbEquiv, hp0, toPerfectCompleteness, reindexVec_apply,
            prodState_apply, ket_apply, Equiv.coe_fn_symm_mk, Prod.mk.injEq, mul_ite, ite_mul,
            one_mul, zero_mul, mul_zero]
          split_ifs <;> simp_all
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, toPerfectCompleteness_step_le
        (Nat.zero_le _), unitaryLeft_mul, unitaryEquiv_mul, hinitV, unitaryLeft_liftStep_embedFlags]
  | t + 1, ht => by
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter,
        stateAfter_toPerfectCompleteness P' P hp0 hinit hturn t (by omega),
        ite_eq_right (show t ≠ m / 2 by omega), unitaryLeft_one, unitaryEquiv_one,
        unitaryRight_embedFlags, hturn ⟨t, by omega⟩,
        toPerfectCompleteness_step_le ht, unitaryLeft_mul, unitaryEquiv_mul,
        unitaryLeft_liftStep_embedFlags]

/-- Final state of a prover for `toPerfectCompleteness V a` in terms of a compatible prover
for `V` and the final prover turn. -/
private theorem finalState_toPerfectCompleteness
    (P' : UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg)
    (P : UnitaryProver V ((Bool × VReg) × PReg)) (hp0 : P.p0 = ((false, V.v0), P'.p0))
    (hinit : P.initState = reindexVec (absorbMsgEquiv VReg MReg PReg) P'.initState)
    (hturn : ∀ i : Fin (m / 2),
      P.turn i = reindexUnitary (absorbMsgEquiv VReg MReg PReg) (P'.turn ⟨i.val, by omega⟩)) :
    P'.finalState =
      unitaryEquiv (unitaryLeft (liftFlag VReg MReg (rotA a ha0 ha1) *
          permUnitary (finEquiv VReg MReg)))
        (unitaryEquiv (unitaryRight (P'.turn ⟨m / 2, by omega⟩))
          (unitaryEquiv (unitaryLeft (permUnitary (accSwapEquiv VReg MReg V.acc)))
            (embedFlags P.finalState))) := by
  have hcast : P'.finalState = P'.stateAfter (m / 2 + 1) (by omega) := by
    unfold UnitaryProver.finalState
    congr 1
    omega
  rw [hcast, UnitaryProver.stateAfter, stateAfter_toPerfectCompleteness P' P hp0 hinit hturn
    (m / 2) le_rfl, ite_eq_left rfl, toPerfectCompleteness_step_last]
  rfl

/-! ### Final-step analysis -/

private theorem unitaryLeft_permUnitary_eq_reindexVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (σ : ι × κ ≃ ι × κ) (Θ : EuclideanSpace ℂ ((ι × κ) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary σ)) Θ =
      reindexVec (Equiv.prodCongr σ (Equiv.refl PReg)) Θ := by
  ext ⟨x, p⟩
  rw [unitaryEquiv_unitaryLeft_permUnitary_apply]
  rfl

private theorem unitaryLeft_liftFlag_apply (R : unitaryGroup Bool ℂ)
    (Θ : EuclideanSpace ℂ (((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg))
    (A Q : Bool) (v : VReg) (y : Bool × VReg × MReg) (p : PReg) :
    (unitaryEquiv (unitaryLeft (τ := PReg) (liftFlag VReg MReg R)) Θ).ofLp (((A, Q, v), y), p) =
      (R : Matrix Bool Bool ℂ) A true * Θ.ofLp (((true, Q, v), y), p) +
        (R : Matrix Bool Bool ℂ) A false * Θ.ofLp (((false, Q, v), y), p) := by
  rw [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.kronecker_one_mulVec_apply, liftFlag, reindexUnitary_coe, kronUnitary_coe,
    OneMemClass.coe_one, submatrix_mulVec_equiv, Function.comp_apply,
    Matrix.kronecker_one_mulVec_apply]
  simp [Matrix.mulVec, dotProduct, flagEquiv]

/-- The `Q = false`, `d = b` amplitudes of the `A = b` branch of a protocol state. -/
private noncomputable def branchVec
    (Φ : EuclideanSpace ℂ (((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg)) (b : Bool) :
    EuclideanSpace ℂ ((VReg × VReg × MReg) × PReg) :=
  WithLp.toLp 2 fun k => Φ.ofLp (((b, false, k.1.1), (b, k.1.2.1, k.1.2.2)), k.2)

/-- After the final verifier step, the acceptance probability is the squared norm of the
`rotA a`-weighted superposition of the two flag branches. -/
private theorem acceptProbVec_finalStep
    (Φ : EuclideanSpace ℂ (((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg))
    (hQ : ∀ A v y p, Φ.ofLp (((A, true, v), y), p) = 0) :
    acceptProbVec (({false} ×ˢ ({false} ×ˢ univ) : Finset (Bool × Bool × VReg)))
        (unitaryEquiv (unitaryLeft (liftFlag VReg MReg (rotA a ha0 ha1) *
          permUnitary (finEquiv VReg MReg))) Φ) =
      ‖(Real.sqrt (1 - a) : ℂ) • branchVec Φ false + (Real.sqrt a : ℂ) • branchVec Φ true‖ ^ 2 := by
  have hcoord (v : VReg) (d : Bool) (w : VReg) (mm : MReg) (p : PReg) :
      (unitaryEquiv (unitaryLeft (liftFlag VReg MReg (rotA a ha0 ha1) *
          permUnitary (finEquiv VReg MReg))) Φ).ofLp (((false, false, v), (d, w, mm)), p) =
        if d then 0 else ((Real.sqrt (1 - a) : ℂ) • branchVec Φ false +
          (Real.sqrt a : ℂ) • branchVec Φ true).ofLp ((v, w, mm), p) := by
    rw [unitaryLeft_mul, unitaryEquiv_mul, unitaryLeft_liftFlag_apply,
      unitaryEquiv_unitaryLeft_permUnitary_apply, unitaryEquiv_unitaryLeft_permUnitary_apply]
    cases d <;> simp [finEquiv, rotA, branchVec, hQ, add_comm]
  unfold acceptProbVec measureProb
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
  simp [-unitaryEquiv_apply, Fintype.sum_prod_type, hcoord]

omit [DecidableEq MReg] [DecidableEq PReg] in
private theorem norm_sq_branchVec_le
    (Φ : EuclideanSpace ℂ (((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg)) (b : Bool) :
    ‖branchVec Φ b‖ ^ 2 ≤ acceptProbVec (univ.filter fun x : Bool × Bool × VReg => x.1 = b) Φ := by
  let emb : (VReg × VReg × MReg) × PReg ↪ ((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg :=
    ⟨fun k => (((b, false, k.1.1), (b, k.1.2.1, k.1.2.2)), k.2), fun k k' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.1.2.2 (Prod.ext h.1.2.2.1 h.1.2.2.2)) h.2⟩
  rw [EuclideanSpace.norm_sq_eq]
  unfold acceptProbVec measureProb
  calc ∑ k, ‖(branchVec Φ b).ofLp k‖ ^ 2 = ∑ z ∈ univ.map emb, ‖Φ.ofLp z‖ ^ 2 := by
        rw [sum_map]
        rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun z hz => by
        obtain ⟨k, -, rfl⟩ := mem_map.mp hz
        simp [emb]) fun _ _ _ => by positivity

/-- Probability that the step-`m / 2` gadget sets the flag `A = b`. -/
private theorem acceptProbVec_accSwap_embedFlags
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × ((Bool × VReg) × PReg))) (b : Bool) :
    acceptProbVec (univ.filter fun x : Bool × Bool × VReg => x.1 = b)
        (unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (accSwapEquiv VReg MReg V.acc)))
          (embedFlags ψ)) =
      measureProb ψ (univ.filter fun x => (decide (x.1.1 ∈ V.acc) && x.2.1.1) = b) := by
  rw [unitaryLeft_permUnitary_eq_reindexVec]
  unfold acceptProbVec embedFlags
  rw [measureProb_reindexVec, measureProb_reindexVec, measureProb_prodState_ket]
  congr 1
  ext ⟨⟨v, mm⟩, ⟨⟨d, w⟩, p⟩⟩
  simp [accSwapEquiv, absorbEquiv]

/-! ### Elementary bounds on `(√(a x) + √((1 - a)(1 - x)))²` -/

private theorem sq_sqrt_mul_add_eq {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    (Real.sqrt a * Real.sqrt x + Real.sqrt (1 - a) * Real.sqrt (1 - x)) ^ 2 =
      1 - (Real.sqrt a * Real.sqrt (1 - x) - Real.sqrt (1 - a) * Real.sqrt x) ^ 2 := by
  linear_combination (Real.sqrt x ^ 2 + Real.sqrt (1 - x) ^ 2) *
      (Real.sq_sqrt ha0 + Real.sq_sqrt (show 0 ≤ 1 - a by linarith)) +
    Real.sq_sqrt hx0 + Real.sq_sqrt (show 0 ≤ 1 - x by linarith)

private theorem sqrt_mul_sub_mul_mul_add {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    (Real.sqrt a * Real.sqrt (1 - x) - Real.sqrt (1 - a) * Real.sqrt x) *
        (Real.sqrt a * Real.sqrt (1 - x) + Real.sqrt (1 - a) * Real.sqrt x) = a - x := by
  linear_combination (Real.sqrt (1 - x) ^ 2) * Real.sq_sqrt ha0 +
    a * Real.sq_sqrt (show 0 ≤ 1 - x by linarith) -
    Real.sqrt x ^ 2 * Real.sq_sqrt (show 0 ≤ 1 - a by linarith) -
    (1 - a) * Real.sq_sqrt hx0

/-- `(√(a x) + √((1 - a)(1 - x)))² ≤ 1 - (a - x)²` for `a, x ∈ [0, 1]`. -/
private theorem sq_sqrt_mul_add_le_one_sub_sq {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (Real.sqrt a * Real.sqrt x + Real.sqrt (1 - a) * Real.sqrt (1 - x)) ^ 2 ≤ 1 - (a - x) ^ 2 := by
  have hS : (Real.sqrt a * Real.sqrt (1 - x) + Real.sqrt (1 - a) * Real.sqrt x) ^ 2 ≤ 1 := by
    have h := sq_sqrt_mul_add_eq ha0 ha1 (show 0 ≤ 1 - x by linarith) (by linarith : 1 - x ≤ 1)
    rw [sub_sub_cancel] at h
    rw [h]
    linarith [sq_nonneg (Real.sqrt a * Real.sqrt x - Real.sqrt (1 - a) * Real.sqrt (1 - x))]
  rw [sq_sqrt_mul_add_eq ha0 ha1 hx0 hx1, ← sqrt_mul_sub_mul_mul_add ha0 ha1 hx0 hx1, mul_pow]
  nlinarith [mul_le_of_le_one_right (sq_nonneg
    (Real.sqrt a * Real.sqrt (1 - x) - Real.sqrt (1 - a) * Real.sqrt x)) hS]

private theorem sqrt_mul_le_sqrt_mul {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hxa : x ≤ a) :
    Real.sqrt (1 - a) * Real.sqrt x ≤ Real.sqrt a * Real.sqrt (1 - x) := by
  rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul ha0]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `x ↦ (√(a x) + √((1 - a)(1 - x)))²` is monotone on `[0, a]`. -/
private theorem sq_sqrt_mul_add_mono {a x y : ℝ} (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hya : y ≤ a) :
    (Real.sqrt a * Real.sqrt x + Real.sqrt (1 - a) * Real.sqrt (1 - x)) ^ 2 ≤
      (Real.sqrt a * Real.sqrt y + Real.sqrt (1 - a) * Real.sqrt (1 - y)) ^ 2 := by
  have ha0 : 0 ≤ a := hx0.trans (hxy.trans hya)
  rw [sq_sqrt_mul_add_eq ha0 ha1 hx0 (by linarith), sq_sqrt_mul_add_eq ha0 ha1 (hx0.trans hxy)
    (by linarith)]
  have hDy := sqrt_mul_le_sqrt_mul ha0 ha1 hya
  have h1 : Real.sqrt (1 - y) ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hle := pow_le_pow_left₀ (sub_nonneg.mpr hDy) (show
    Real.sqrt a * Real.sqrt (1 - y) - Real.sqrt (1 - a) * Real.sqrt y ≤
      Real.sqrt a * Real.sqrt (1 - x) - Real.sqrt (1 - a) * Real.sqrt x by
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg a),
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (1 - a))]) 2
  linarith

/-- `1 - (√(a x) + √((1 - a)(1 - x)))² ≤ a - x` for `0 ≤ x ≤ a ≤ 1`. -/
private theorem one_sub_le_sub_of_le {a x : ℝ} (ha1 : a ≤ 1) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    1 - (Real.sqrt a * Real.sqrt x + Real.sqrt (1 - a) * Real.sqrt (1 - x)) ^ 2 ≤ a - x := by
  have ha0 : 0 ≤ a := hx0.trans hxa
  have hD := sqrt_mul_le_sqrt_mul ha0 ha1 hxa
  rw [sq_sqrt_mul_add_eq ha0 ha1 hx0 (by linarith), ← sqrt_mul_sub_mul_mul_add ha0 ha1 hx0
    (by linarith)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - a)) (Real.sqrt_nonneg x)]

/-! ### Soundness -/

private theorem norm_sq_smul_add_smul_le {κ : Type*} [Fintype κ] {x y : EuclideanSpace ℂ κ}
    {a q : ℝ} (hx : ‖x‖ ^ 2 ≤ 1 - q) (hy : ‖y‖ ^ 2 ≤ q) :
    ‖(Real.sqrt (1 - a) : ℂ) • x + (Real.sqrt a : ℂ) • y‖ ^ 2 ≤
      (Real.sqrt a * Real.sqrt q + Real.sqrt (1 - a) * Real.sqrt (1 - q)) ^ 2 := by
  have hx' : ‖x‖ ≤ Real.sqrt (1 - q) := (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have hy' : ‖y‖ ≤ Real.sqrt q := (le_abs_self _).trans (Real.abs_le_sqrt hy)
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left hx' (Real.sqrt_nonneg (1 - a)),
    mul_le_mul_of_nonneg_left hy' (Real.sqrt_nonneg a)]

/-- Every prover for `toPerfectCompleteness V a` is bounded by `(√(a q) + √((1 - a)(1 - q)))²`,
where `q` is at most the acceptance probability of the absorbed prover for `V`. -/
private theorem acceptProb_le_of_absorbProver
    (P' : UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ (absorbProver P').acceptProb ∧
      P'.acceptProb ≤ (Real.sqrt a * Real.sqrt q + Real.sqrt (1 - a) * Real.sqrt (1 - q)) ^ 2 := by
  set ψ := (absorbProver P').finalState
  set Ξ := unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (accSwapEquiv VReg MReg V.acc)))
    (embedFlags ψ)
  set Φ := unitaryEquiv (unitaryRight (P'.turn ⟨m / 2, by omega⟩)) Ξ
  set S := univ.filter fun x : (VReg × MReg) × ((Bool × VReg) × PReg) =>
    (decide (x.1.1 ∈ V.acc) && x.2.1.1) = true
  have hψ : ‖ψ‖ = 1 := (absorbProver P').norm_stateAfter _ _
  have hX (b : Bool) : ‖branchVec Φ b‖ ^ 2 ≤
      measureProb ψ (univ.filter fun x => (decide (x.1.1 ∈ V.acc) && x.2.1.1) = b) :=
    (norm_sq_branchVec_le Φ b).trans_eq (by
      rw [acceptProbVec_unitaryRight, acceptProbVec_accSwap_embedFlags])
  have hfalse : measureProb ψ (univ.filter fun x => (decide (x.1.1 ∈ V.acc) && x.2.1.1) = false) =
      1 - measureProb ψ S := by
    have h := measureProb_compl ψ S
    rw [hψ, one_pow] at h
    rw [← h]
    congr 1
    ext x
    simp [S]
  have hΞ (A : Bool) (v : VReg) (y : Bool × VReg × MReg) (p : PReg) :
      Ξ.ofLp (((A, true, v), y), p) = 0 := by
    simp [Ξ, unitaryEquiv_unitaryLeft_permUnitary_apply, embedFlags, accSwapEquiv, absorbEquiv]
  have hQ : ∀ A v y p, Φ.ofLp (((A, true, v), y), p) = 0 := by
    intro A v y p
    simp only [Φ, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun ⟨⟨vv, y'⟩, p'⟩ _ => ?_
    rw [unitaryRight_apply]
    split_ifs with h
    · subst h
      rw [hΞ, mul_zero]
    · rw [zero_mul]
  refine ⟨measureProb ψ S, measureProb_nonneg _ _, measureProb_mono _ fun x hx => ?_, ?_⟩
  · simp only [S, mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    exact hx.1
  · unfold UnitaryProver.acceptProb
    rw [finalState_toPerfectCompleteness P' (absorbProver P') rfl rfl fun _ => rfl,
      show (toPerfectCompleteness V a ha0 ha1).acc =
        ({false} ×ˢ ({false} ×ˢ univ) : Finset (Bool × Bool × VReg)) from rfl,
      acceptProbVec_finalStep Φ hQ]
    exact norm_sq_smul_add_smul_le ((hX false).trans_eq hfalse) (hX true)

/-- Single-instance finite-dimensional soundness of `toPerfectCompleteness`: if
`qipUnitaryValue V ≤ b ≤ a`, then `toPerfectCompleteness V a` has value at most
`(√(a b) + √((1 - a)(1 - b)))² ≤ 1 - (a - b)²`. -/
theorem toPerfectCompleteness_soundness (V : QIPVerifier m VReg MReg) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {b : ℝ} (hV : qipUnitaryValue V ≤ b) (hba : b ≤ a) :
    qipUnitaryValue (toPerfectCompleteness V a ha0 ha1) ≤
        (Real.sqrt (a * b) + Real.sqrt ((1 - a) * (1 - b))) ^ 2 ∧
      qipUnitaryValue (toPerfectCompleteness V a ha0 ha1) ≤ 1 - (a - b) ^ 2 := by
  have hb0 : 0 ≤ b := (qipUnitaryValue_nonneg V).trans hV
  have hbound : qipUnitaryValue (toPerfectCompleteness V a ha0 ha1) ≤
      (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b)) ^ 2 := by
    refine (qipUnitaryValue_le_iff _).mpr fun d P' => ?_
    have : Nonempty ((Bool × VReg) × Fin (d + 1)) := ⟨((false, V.v0), 0)⟩
    obtain ⟨q, hq0, hqP, hP'⟩ := acceptProb_le_of_absorbProver P'
    exact hP'.trans (sq_sqrt_mul_add_mono ha1 hq0
      (hqP.trans ((acceptProb_le_qipUnitaryValue V _).trans hV)) hba)
  rw [Real.sqrt_mul ha0, Real.sqrt_mul (by linarith)]
  exact ⟨hbound, hbound.trans (sq_sqrt_mul_add_le_one_sub_sq ha0 ha1 hb0 (hba.trans ha1))⟩

/-! ### Provers carrying an untouched ancilla -/

section Ancilla

variable {X : Type*} [Fintype X] [DecidableEq X]

variable (VReg MReg PReg X) in
/-- `(x, (vm, p)) ↦ (vm, (x, p))`. -/
private def ancillaEquiv : X × ((VReg × MReg) × PReg) ≃ (VReg × MReg) × (X × PReg) where
  toFun := fun (x, (vm, p)) => (vm, (x, p))
  invFun := fun (vm, (x, p)) => (x, (vm, p))
  left_inv _ := rfl
  right_inv _ := rfl

variable (MReg PReg X) in
/-- `(x, (m, p)) ↦ (m, (x, p))`. -/
private def ancillaMsgEquiv : X × (MReg × PReg) ≃ MReg × (X × PReg) where
  toFun := fun (x, (mm, p)) => (mm, (x, p))
  invFun := fun (mm, (x, p)) => (x, (mm, p))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A prover for `V` that additionally carries an ancilla register `X` prepared as `W |x0⟩`
(in its initial state for odd `m`, in its first turn for even `m`) and never touched again. -/
private noncomputable def withAncilla (P : UnitaryProver V PReg) (x0 : X)
    (W : unitaryGroup X ℂ) : UnitaryProver V (X × PReg) where
  p0 := (x0, P.p0)
  initState := reindexVec (ancillaMsgEquiv MReg PReg X)
    (prodState (unitaryEquiv W (ket x0)) P.initState)
  norm_initState := by
    rw [LinearIsometryEquiv.norm_map, norm_prodState, LinearIsometryEquiv.norm_map, norm_ket,
      P.norm_initState, one_mul]
  turn i := reindexUnitary (ancillaMsgEquiv MReg PReg X) (kronUnitary 1 (P.turn i)) *
    if m % 2 = 0 ∧ i.val = 0 then
      reindexUnitary (ancillaMsgEquiv MReg PReg X) (kronUnitary W 1)
    else 1

private theorem unitaryLeft_ancilla (U : unitaryGroup (VReg × MReg) ℂ) (χ : EuclideanSpace ℂ X)
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := X × PReg) U)
        (reindexVec (ancillaEquiv VReg MReg PReg X) (prodState χ φ)) =
      reindexVec (ancillaEquiv VReg MReg PReg X)
        (prodState χ (unitaryEquiv (unitaryLeft U) φ)) := by
  simpa only [unitaryEquiv_one] using unitaryEquiv_reindexVec_prodState
    (ancillaEquiv VReg MReg PReg X) (unitaryLeft U) 1 (unitaryLeft U)
    (fun x' ⟨⟨v', mm'⟩, p'⟩ x ⟨⟨v, mm⟩, p⟩ => by
      simp only [ancillaEquiv, Equiv.coe_fn_mk, unitaryLeft_apply, OneMemClass.coe_one,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hx : x' = x <;> by_cases hp : p' = p <;> simp [hx, hp]) χ φ

private theorem unitaryRight_ancilla (U₁ : unitaryGroup X ℂ) (U₂ : unitaryGroup (MReg × PReg) ℂ)
    (χ : EuclideanSpace ℂ X) (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryRight (ι := VReg)
        (reindexUnitary (ancillaMsgEquiv MReg PReg X) (kronUnitary U₁ U₂)))
        (reindexVec (ancillaEquiv VReg MReg PReg X) (prodState χ φ)) =
      reindexVec (ancillaEquiv VReg MReg PReg X)
        (prodState (unitaryEquiv U₁ χ) (unitaryEquiv (unitaryRight U₂) φ)) :=
  unitaryEquiv_reindexVec_prodState (ancillaEquiv VReg MReg PReg X) _ U₁ (unitaryRight U₂)
    (fun x' ⟨⟨v', mm'⟩, p'⟩ x ⟨⟨v, mm⟩, p⟩ => by
      simp only [ancillaEquiv, ancillaMsgEquiv, Equiv.coe_fn_mk, unitaryRight_apply,
        reindexUnitary_coe, kronUnitary_coe, submatrix_apply, Equiv.coe_fn_symm_mk,
        kroneckerMap_apply]
      split_ifs <;> simp) χ φ

private theorem stateAfter_withAncilla (P : UnitaryProver V PReg) (x0 : X)
    (W : unitaryGroup X ℂ) : ∀ (t : ℕ) (ht : t ≤ m / 2),
    (withAncilla P x0 W).stateAfter t ht = reindexVec (ancillaEquiv VReg MReg PReg X)
      (prodState (if m % 2 = 0 ∧ t = 0 then ket x0 else unitaryEquiv W (ket x0))
        (P.stateAfter t ht))
  | 0, ht => by
      have hinit : (withAncilla P x0 W).initVec = reindexVec (ancillaEquiv VReg MReg PReg X)
          (prodState (if m % 2 = 0 ∧ 0 = 0 then ket x0 else unitaryEquiv W (ket x0))
            P.initVec) := by
        ext ⟨⟨v, mm⟩, ⟨x, p⟩⟩
        unfold UnitaryProver.initVec
        by_cases hm : m % 2 = 1
        · simp [hm, withAncilla, ancillaEquiv, ancillaMsgEquiv, reindexVec_apply,
            prodState_apply, ket_apply]
        · simp only [show m % 2 = 0 by omega, withAncilla, ancillaEquiv, reindexVec_apply,
            prodState_apply, ket_apply, Equiv.coe_fn_symm_mk, and_self, ↓reduceIte, mul_ite,
            mul_one]
          split_ifs <;> simp_all
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, hinit, unitaryLeft_ancilla]
  | t + 1, ht => by
      have hturn : (withAncilla P x0 W).turn ⟨t, ht⟩ =
          reindexUnitary (ancillaMsgEquiv MReg PReg X) (kronUnitary 1 (P.turn ⟨t, ht⟩)) *
            if m % 2 = 0 ∧ t = 0 then
              reindexUnitary (ancillaMsgEquiv MReg PReg X) (kronUnitary W 1)
            else 1 := rfl
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter,
        stateAfter_withAncilla P x0 W t (by omega), hturn, unitaryRight_mul, unitaryEquiv_mul]
      simp only [show ¬ (m % 2 = 0 ∧ t + 1 = 0) by omega, ↓reduceIte]
      by_cases h : m % 2 = 0 ∧ t = 0
      · simp only [h, and_self, ↓reduceIte]
        rw [unitaryRight_ancilla, unitaryRight_ancilla, unitaryLeft_ancilla, unitaryEquiv_one,
          unitaryRight_one, unitaryEquiv_one]
      · simp only [h, ↓reduceIte]
        rw [unitaryRight_one, unitaryEquiv_one, unitaryRight_ancilla, unitaryLeft_ancilla,
          unitaryEquiv_one]

end Ancilla

/-! ### Completeness -/

/-- The prover for `toPerfectCompleteness V a` that plays a prover for `V` holding the message
coordinates `(d, w)` and then plays `U` in its final turn. -/
private noncomputable def unabsorbProver (P : UnitaryProver V ((Bool × VReg) × PReg))
    (U : unitaryGroup ((Bool × VReg × MReg) × PReg) ℂ) :
    UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg where
  p0 := P.p0.2
  initState := (reindexVec (absorbMsgEquiv VReg MReg PReg)).symm P.initState
  norm_initState := by rw [LinearIsometryEquiv.norm_map, P.norm_initState]
  turn i := if h : i.val < m / 2 then
      reindexUnitary (absorbMsgEquiv VReg MReg PReg).symm (P.turn ⟨i.val, h⟩)
    else U

/-- The coin state `√(1 - t) |false⟩ + √t |true⟩` on the prover's flag qubit `d`. -/
private noncomputable def coinState (t : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun d => if d then (Real.sqrt t : ℂ) else (Real.sqrt (1 - t) : ℂ)

private theorem norm_coinState {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖coinState t‖ = 1 := by
  have h : ‖coinState t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp [coinState, Complex.norm_real, Real.sq_sqrt ht0, Real.sq_sqrt (show 0 ≤ 1 - t by linarith)]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [h, one_pow])

variable (VReg MReg PReg) in
/-- `((Q, v), (A, (y, p))) ↦ (((A, Q, v), y), p)`. -/
private def honestEquiv :
    (Bool × VReg) × (Bool × ((Bool × VReg × MReg) × PReg)) ≃
      ((Bool × Bool × VReg) × (Bool × VReg × MReg)) × PReg where
  toFun := fun ((Q, v), (A, (y, p))) => (((A, Q, v), y), p)
  invFun := fun (((A, Q, v), y), p) => ((Q, v), (A, (y, p)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two flag branches `A = b` of the honest state right after step `m / 2`. -/
private noncomputable def honestBranches (acc : Finset VReg) (δ : EuclideanSpace ℂ Bool)
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    EuclideanSpace ℂ (Bool × ((Bool × VReg × MReg) × PReg)) :=
  WithLp.toLp 2 fun x => if x.1 = (decide (x.2.1.2.1 ∈ acc) && x.2.1.1) then
    δ.ofLp x.2.1.1 * φ.ofLp ((x.2.1.2.1, x.2.1.2.2), x.2.2) else 0

private theorem accSwap_embedFlags_ancilla (δ : EuclideanSpace ℂ Bool)
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (accSwapEquiv VReg MReg V.acc)))
        (embedFlags (reindexVec (ancillaEquiv VReg MReg PReg (Bool × VReg))
          (prodState (prodState δ (ket V.v0)) φ))) =
      reindexVec (honestEquiv VReg MReg PReg)
        (prodState (ket (false, V.v0)) (honestBranches V.acc δ φ)) := by
  ext ⟨⟨⟨A, Q, v⟩, ⟨d, w, mm⟩⟩, p⟩
  rw [unitaryEquiv_unitaryLeft_permUnitary_apply]
  simp only [embedFlags, accSwapEquiv, absorbEquiv, ancillaEquiv, honestEquiv, honestBranches,
    reindexVec_apply, prodState_apply, ket_apply, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
  by_cases hQ : Q = false <;> by_cases hv : v = V.v0 <;>
    by_cases hA : A = (decide (w ∈ V.acc) && d) <;> simp [hQ, hv, hA]

private theorem unitaryRight_honest (U : unitaryGroup ((Bool × VReg × MReg) × PReg) ℂ)
    (c : Bool × VReg) (ζ : EuclideanSpace ℂ (Bool × ((Bool × VReg × MReg) × PReg))) :
    unitaryEquiv (unitaryRight (ι := Bool × Bool × VReg) U)
        (reindexVec (honestEquiv VReg MReg PReg) (prodState (ket c) ζ)) =
      reindexVec (honestEquiv VReg MReg PReg)
        (prodState (ket c) (unitaryEquiv (kronUnitary 1 U) ζ)) := by
  simpa only [unitaryEquiv_one] using unitaryEquiv_reindexVec_prodState
    (honestEquiv VReg MReg PReg) (unitaryRight U) 1 (kronUnitary 1 U)
    (fun ⟨Q', v'⟩ ⟨A', ⟨y', p'⟩⟩ ⟨Q, v⟩ ⟨A, ⟨y, p⟩⟩ => by
      simp only [honestEquiv, Equiv.coe_fn_mk, unitaryRight_apply, kronUnitary_coe,
        kroneckerMap_apply, OneMemClass.coe_one, Matrix.one_apply, Prod.mk.injEq]
      by_cases hA : A' = A <;> by_cases hQ : Q' = Q <;> by_cases hv : v' = v <;>
        simp [hA, hQ, hv]) (ket c) ζ

omit [DecidableEq PReg] in
private theorem norm_sq_condState_true_honestBranches {t : ℝ} (ht0 : 0 ≤ t)
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    ‖condState true (honestBranches V.acc (coinState t) φ)‖ ^ 2 = t * acceptProbVec V.acc φ := by
  have hpt (d : Bool) (w : VReg) (mm : MReg) (p : PReg) :
      ‖(condState true (honestBranches V.acc (coinState t) φ)).ofLp ((d, w, mm), p)‖ ^ 2 =
        if d then t * (if w ∈ V.acc then ‖φ.ofLp ((w, mm), p)‖ ^ 2 else 0) else 0 := by
    cases d <;> by_cases hw : w ∈ V.acc <;>
      simp [honestBranches, coinState, hw, Complex.norm_real, mul_pow, Real.sq_sqrt ht0]
  rw [EuclideanSpace.norm_sq_eq]
  unfold acceptProbVec measureProb
  rw [Finset.sum_filter, Finset.mul_sum]
  simp only [Fintype.sum_prod_type, hpt, Fintype.sum_bool, ↓reduceIte, Finset.sum_const_zero,
    add_zero, Bool.false_eq_true]

omit [DecidableEq VReg] [DecidableEq MReg] [DecidableEq PReg] in
private theorem norm_sq_condState_honestBranches
    (ζ : EuclideanSpace ℂ (Bool × ((Bool × VReg × MReg) × PReg))) :
    ‖ζ‖ ^ 2 = ‖condState false ζ‖ ^ 2 + ‖condState true ζ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [condState_apply]

/-- The two flag branches are orthogonal, so one prover unitary sends branch `A = b` to
`‖branch b‖ |b, w0, m0, p0⟩`. -/
private theorem exists_unitary_honestBranches (acc : Finset VReg) (δ : EuclideanSpace ℂ Bool)
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) (w0 : VReg) (m0 : MReg) (p0 : PReg) :
    ∃ U : unitaryGroup ((Bool × VReg × MReg) × PReg) ℂ, ∀ b,
      unitaryEquiv U (condState b (honestBranches acc δ φ)) =
        ((‖condState b (honestBranches acc δ φ)‖ : ℝ) : ℂ) • ket ((b, w0, m0), p0) := by
  refine exists_unitary_of_inner_eq _ _ fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp [inner_self_eq_norm_sq_to_K, norm_smul]
  · have hR : ⟪((‖condState i (honestBranches acc δ φ)‖ : ℝ) : ℂ) • ket ((i, w0, m0), p0),
        ((‖condState j (honestBranches acc δ φ)‖ : ℝ) : ℂ) • ket ((j, w0, m0), p0)⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right]
      simp [ket, EuclideanSpace.inner_single_left, hij]
    rw [hR, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [condState_apply, honestBranches, RCLike.inner_apply]
    split_ifs with h1 h2 <;> simp_all

/-- Single-instance finite-dimensional completeness of `toPerfectCompleteness` (`1 ≤ m`): from any
prover `P` for `V` and any `t ∈ [0, 1]`, the prover that also sends `√(1 - t) |0⟩ + √t |1⟩` as `d`
and then disentangles the two flag branches accepts with probability exactly
`(√(a q) + √((1 - a)(1 - q)))²` for `q = t * P.acceptProb`. -/
theorem toPerfectCompleteness_completeness (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (P : UnitaryProver V PReg) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ Q : UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg,
      Q.acceptProb = (Real.sqrt (a * (t * P.acceptProb)) +
        Real.sqrt ((1 - a) * (1 - t * P.acceptProb))) ^ 2 := by
  obtain ⟨W, hW⟩ := exists_unitary_ket_eq ((false, V.v0) : Bool × VReg)
    (show ‖prodState (coinState t) (ket V.v0)‖ = 1 by
      rw [norm_prodState, norm_coinState ht0 ht1, norm_ket, one_mul])
  obtain ⟨U, hU⟩ := exists_unitary_honestBranches V.acc (coinState t) P.finalState V.v0 V.m0 P.p0
  set ζ := honestBranches V.acc (coinState t) P.finalState
  set PA := withAncilla P ((false, V.v0) : Bool × VReg) W
  have hfin : PA.finalState = reindexVec (ancillaEquiv VReg MReg PReg (Bool × VReg))
      (prodState (prodState (coinState t) (ket V.v0)) P.finalState) := by
    unfold UnitaryProver.finalState
    rw [stateAfter_withAncilla, ite_eq_right (show ¬ (m % 2 = 0 ∧ m / 2 = 0) by omega), hW]
  set Q : UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg := unabsorbProver PA U
  have hlast : Q.turn ⟨m / 2, by omega⟩ = U := dite_eq_right (lt_irrefl _)
  set Φ := reindexVec (honestEquiv VReg MReg PReg)
    (prodState (ket (false, V.v0)) (unitaryEquiv (kronUnitary 1 U) ζ))
  have hη (b : Bool) (x : (Bool × VReg × MReg) × PReg) :
      (unitaryEquiv (kronUnitary 1 U) ζ).ofLp (b, x) = (unitaryEquiv U (condState b ζ)).ofLp x := by
    simp only [unitaryEquiv_apply, kronUnitary_coe, OneMemClass.coe_one,
      Cslib.ForMathlib.Matrix.one_kronecker_mulVec_apply]
    congr 2
    funext k
    exact (condState_apply b ζ k).symm
  have hbranch (b : Bool) : branchVec Φ b =
      ((‖condState b ζ‖ : ℝ) : ℂ) • ket ((V.v0, V.v0, V.m0), P.p0) := by
    ext ⟨⟨v, w, mm⟩, p⟩
    simp only [branchVec, Φ, honestEquiv, reindexVec_apply, Equiv.coe_fn_symm_mk, prodState_apply,
      hη, hU]
    by_cases hv : v = V.v0 <;> simp [hv, ket_apply]
  have hQ : ∀ A v y p, Φ.ofLp (((A, true, v), y), p) = 0 := by
    intro A v y p
    simp [Φ, honestEquiv]
  have hnorm : ‖ζ‖ = 1 := by
    have h := congrArg norm (accSwap_embedFlags_ancilla (V := V) (PReg := PReg) (coinState t)
      P.finalState)
    have h' : ‖ζ‖ = ‖P.finalState‖ := by
      simpa [embedFlags, norm_prodState, norm_coinState ht0 ht1] using h.symm
    exact h'.trans (P.norm_stateAfter _ _)
  have htrue := norm_sq_condState_true_honestBranches (V := V) ht0 P.finalState
  have hfalse : ‖condState false ζ‖ ^ 2 = 1 - t * P.acceptProb := by
    have h := norm_sq_condState_honestBranches ζ
    rw [hnorm, one_pow] at h
    unfold UnitaryProver.acceptProb
    linarith
  refine ⟨Q, ?_⟩
  unfold UnitaryProver.acceptProb
  rw [finalState_toPerfectCompleteness Q PA rfl (LinearIsometryEquiv.apply_symm_apply _ _).symm
      (fun i => by simp [Q, unabsorbProver, reindexUnitary_reindexUnitary_symm]), hlast, hfin,
    accSwap_embedFlags_ancilla, unitaryRight_honest,
    show (toPerfectCompleteness V a ha0 ha1).acc =
      ({false} ×ˢ ({false} ×ˢ univ) : Finset (Bool × Bool × VReg)) from rfl,
    acceptProbVec_finalStep Φ hQ, hbranch, hbranch, smul_smul, smul_smul, ← add_smul, norm_smul,
    norm_ket, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_sq (norm_nonneg (condState false ζ)),
    ← Real.sqrt_sq (norm_nonneg (condState true ζ)),
    hfalse, htrue, Real.sqrt_mul ha0, Real.sqrt_mul (show 0 ≤ 1 - a by linarith)]
  unfold UnitaryProver.acceptProb
  ring

/-- Perfect completeness of `toPerfectCompleteness` (`1 ≤ m`): if some prover for `V` accepts with
probability at least `a`, then some prover for `toPerfectCompleteness V a` accepts with
probability exactly `1`. -/
theorem toPerfectCompleteness_perfect (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (P : UnitaryProver V PReg) (hP : a ≤ P.acceptProb) :
    ∃ Q : UnitaryProver (toPerfectCompleteness V a ha0 ha1) PReg, Q.acceptProb = 1 := by
  have hp0 : 0 ≤ P.acceptProb := ha0.trans hP
  obtain ⟨t, ht0, ht1, htp⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * P.acceptProb = a := by
    rcases hp0.eq_or_lt with hp | hp
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨a / P.acceptProb, div_nonneg ha0 hp.le, (div_le_one hp).mpr hP,
        div_mul_cancel₀ a hp.ne'⟩
  obtain ⟨Q, hQ⟩ := toPerfectCompleteness_completeness V hm a ha0 ha1 P ht0 ht1
  refine ⟨Q, hQ.trans ?_⟩
  rw [htp, Real.sqrt_mul_self ha0, Real.sqrt_mul_self (by linarith)]
  ring

/-- If `a ≤ qipUnitaryValue V` (`1 ≤ m`), then `toPerfectCompleteness V a` has optimal value
exactly `1`. -/
theorem qipUnitaryValue_toPerfectCompleteness_eq_one (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hV : a ≤ qipUnitaryValue V) :
    qipUnitaryValue (toPerfectCompleteness V a ha0 ha1) = 1 := by
  refine le_antisymm (qipUnitaryValue_le_one _) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨_, ⟨d, P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup (s := unitaryAcceptProbs V)
    ⟨_, 0, trivialUnitaryProver V, rfl⟩ (show qipUnitaryValue V - ε < qipUnitaryValue V by linarith)
  by_cases hap : a ≤ P.acceptProb
  · obtain ⟨Q, hQ⟩ := toPerfectCompleteness_perfect V hm a ha0 ha1 P hap
    linarith [acceptProb_le_qipUnitaryValue (toPerfectCompleteness V a ha0 ha1) Q]
  · have hp0 : 0 ≤ P.acceptProb := measureProb_nonneg _ _
    obtain ⟨Q, hQ⟩ := toPerfectCompleteness_completeness V hm a ha0 ha1 P zero_le_one le_rfl
    rw [one_mul, Real.sqrt_mul ha0, Real.sqrt_mul (by linarith)] at hQ
    linarith [acceptProb_le_qipUnitaryValue (toPerfectCompleteness V a ha0 ha1) Q,
      one_sub_le_sub_of_le ha1 hp0 (not_le.mp hap).le]

end Construction

/-! ### Zero-message padding -/

section Padding

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  {PReg : Type*} [Fintype PReg] [DecidableEq PReg]

/-- Pad a `0`-message verifier to `2` messages by appending an identity final step, giving the
prover one turn that cannot affect acceptance. -/
noncomputable def padZeroToTwo (V : QIPVerifier 0 VReg MReg) : QIPVerifier 2 VReg MReg where
  v0 := V.v0
  m0 := V.m0
  acc := V.acc
  step t := if t.val = 0 then V.step ⟨0, Nat.succ_pos _⟩ else 1

/-- Initial private state of `padZeroToTwo V`. -/
@[simp] theorem padZeroToTwo_v0 (V : QIPVerifier 0 VReg MReg) :
    (padZeroToTwo V).v0 = V.v0 := by rfl

/-- Initial message state of `padZeroToTwo V`. -/
@[simp] theorem padZeroToTwo_m0 (V : QIPVerifier 0 VReg MReg) :
    (padZeroToTwo V).m0 = V.m0 := by rfl

/-- Accepting basis states of `padZeroToTwo V`. -/
@[simp] theorem padZeroToTwo_acc (V : QIPVerifier 0 VReg MReg) :
    (padZeroToTwo V).acc = V.acc := by rfl

/-- First verifier unitary of `padZeroToTwo V`. -/
@[simp] theorem padZeroToTwo_step_zero (V : QIPVerifier 0 VReg MReg) :
    (padZeroToTwo V).step 0 = V.step 0 := by rfl

/-- Final verifier unitary of `padZeroToTwo V`. -/
@[simp] theorem padZeroToTwo_step_one (V : QIPVerifier 0 VReg MReg) :
    (padZeroToTwo V).step 1 = 1 := by rfl

private theorem acceptProb_padZeroToTwo (V : QIPVerifier 0 VReg MReg)
    (Q : UnitaryProver (padZeroToTwo V) PReg) (P : UnitaryProver V PReg) (hp0 : Q.p0 = P.p0) :
    Q.acceptProb = P.acceptProb := by
  have hQ : Q.finalState = unitaryEquiv (unitaryLeft 1)
      (unitaryEquiv (unitaryRight (Q.turn ⟨0, by decide⟩))
        (unitaryEquiv (unitaryLeft (V.step ⟨0, Nat.succ_pos _⟩)) Q.initVec)) := rfl
  have hinit : Q.initVec = P.initVec := by simp [UnitaryProver.initVec, padZeroToTwo, hp0]
  unfold UnitaryProver.acceptProb
  rw [hQ, unitaryLeft_one, unitaryEquiv_one, acceptProbVec_unitaryRight, hinit]
  rfl

/-- `padZeroToTwo` preserves the optimal unitary value exactly. -/
theorem qipUnitaryValue_padZeroToTwo (V : QIPVerifier 0 VReg MReg) :
    qipUnitaryValue (padZeroToTwo V) = qipUnitaryValue V := by
  refine le_antisymm ((qipUnitaryValue_le_iff _).mpr fun d Q => ?_)
    ((qipUnitaryValue_le_iff _).mpr fun d P => ?_)
  · let P : UnitaryProver V (Fin (d + 1)) :=
      ⟨Q.p0, Q.initState, Q.norm_initState, fun t => Fin.elim0 t⟩
    exact (acceptProb_padZeroToTwo V Q P rfl) ▸ acceptProb_le_qipUnitaryValue V P
  · let Q : UnitaryProver (padZeroToTwo V) (Fin (d + 1)) :=
      ⟨P.p0, P.initState, P.norm_initState, fun _ => 1⟩
    exact (acceptProb_padZeroToTwo V Q P rfl).symm ▸ acceptProb_le_qipUnitaryValue _ Q

end Padding

/-! ### Composition with round reduction and parallel repetition -/

section Composition

universe u

variable {m : ℕ} {VReg MReg : Type u} [Fintype VReg] [DecidableEq VReg] [Fintype MReg]
  [DecidableEq MReg]

/-- Single-instance finite-dimensional `3`-message verifier with perfect completeness: apply
`toPerfectCompleteness V a`, compress to `3` messages with `compressToThreeVerifier`, and repeat
`k` times in parallel with `parallelRepeatVerifier`. -/
noncomputable def toThreeMessagePerfect (V : QIPVerifier m VReg MReg) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (k : ℕ) :
    QIPVerifier 3 (Fin k → CompressedVReg (Bool × Bool × VReg) (Bool × VReg × MReg) (m + 2))
      (Fin k → CompressedMReg (Bool × Bool × VReg) (Bool × VReg × MReg) (m + 2)) :=
  parallelRepeatVerifier (compressToThreeVerifier (toPerfectCompleteness V a ha0 ha1) (by omega)) k

/-- Completeness of `toThreeMessagePerfect` (`1 ≤ m`): a prover for `V` accepting with probability
at least `a` yields a prover for `toThreeMessagePerfect V a k` accepting with probability `1`, and
`a ≤ qipUnitaryValue V` yields optimal value `1`. -/
theorem toThreeMessagePerfect_completeness (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    ((∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), a ≤ P.acceptProb) →
      ∃ (d' : ℕ) (Q : UnitaryProver (toThreeMessagePerfect V a ha0 ha1 k) (Fin k → Fin (d' + 1))),
        Q.acceptProb = 1) ∧
    (a ≤ qipUnitaryValue V → qipUnitaryValue (toThreeMessagePerfect V a ha0 ha1 k) = 1) := by
  have hkw := kitaevWatrous_m_to_three (toPerfectCompleteness V a ha0 ha1) (by omega)
  refine ⟨fun ⟨d, P, hP⟩ => ?_, fun hV => ?_⟩
  · obtain ⟨Q, hQ⟩ := toPerfectCompleteness_perfect V hm a ha0 ha1 P hP
    obtain ⟨d', Q', hQ'⟩ := hkw.1 ⟨d, Q, hQ⟩
    exact ⟨d', parallelRepeatProver Q' k, (qip3_parallel_perfect_completeness hQ' k).1⟩
  · set C := compressToThreeVerifier (toPerfectCompleteness V a ha0 ha1) (by omega)
    have hC : qipUnitaryValue C = 1 :=
      hkw.2.1 (qipUnitaryValue_toPerfectCompleteness_eq_one V hm a ha0 ha1 hV)
    refine le_antisymm (qipUnitaryValue_le_one _) (le_of_forall_sub_le fun ε hε => ?_)
    rcases le_or_gt 1 ε with h1 | h1
    · linarith [qipUnitaryValue_nonneg (toThreeMessagePerfect V a ha0 ha1 k)]
    have hδ : 0 < ε / (k + 1) := by positivity
    have hδ1 : ε / (k + 1) ≤ 1 := (div_le_self hε.le (by linarith)).trans h1.le
    obtain ⟨_, ⟨d, P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup (s := unitaryAcceptProbs C)
      ⟨_, 0, trivialUnitaryProver C, rfl⟩
      (show 1 - ε / (k + 1) < qipUnitaryValue C by linarith)
    have hpow := qip3_parallel_completeness (sub_nonneg.mpr hδ1) hP.le k
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(ε / (k + 1)) by linarith) k
    have hkε : (k : ℝ) * (ε / (k + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [show 1 + -(ε / (k + 1)) = 1 - ε / (k + 1) by ring] at hbern
    have hval : qipUnitaryValue (toThreeMessagePerfect V a ha0 ha1 k) =
        qipUnitaryValue (parallelRepeatVerifier C k) := rfl
    linarith

/-- Soundness of `toThreeMessagePerfect`: if `qipUnitaryValue V ≤ b ≤ a`, then
`toThreeMessagePerfect V a k` has optimal value at most `(1 - (a - b)² / (m + 2)²) ^ k`. -/
theorem toThreeMessagePerfect_soundness (V : QIPVerifier m VReg MReg) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (k : ℕ) {b : ℝ} (hV : qipUnitaryValue V ≤ b) (hba : b ≤ a) :
    qipUnitaryValue (toThreeMessagePerfect V a ha0 ha1 k) ≤
      (1 - (a - b) ^ 2 / ((m : ℝ) + 2) ^ 2) ^ k := by
  have hb0 : 0 ≤ b := (qipUnitaryValue_nonneg V).trans hV
  have h2 := (kitaevWatrous_m_to_three (toPerfectCompleteness V a ha0 ha1) (by omega)).2.2
    (toPerfectCompleteness_soundness V a ha0 ha1 hV hba).2
  rw [sub_sub_cancel, show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring] at h2
  have hs0 : 0 ≤ 1 - (a - b) ^ 2 / ((m : ℝ) + 2) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg (m : ℝ), (m.cast_nonneg : (0 : ℝ) ≤ m)]
  exact qip3_parallel_soundness _ hs0 h2 k

/-- Arbitrarily small soundness: if `qipUnitaryValue V ≤ b < a`, then for every `ε > 0` some
repetition count `k` makes `toThreeMessagePerfect V a k` have optimal value at most `ε`. -/
theorem toThreeMessagePerfect_amplification (V : QIPVerifier m VReg MReg) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {b ε : ℝ} (hV : qipUnitaryValue V ≤ b) (hba : b < a) (hε : 0 < ε) :
    ∃ k : ℕ, qipUnitaryValue (toThreeMessagePerfect V a ha0 ha1 k) ≤ ε := by
  have hpos : 0 < (a - b) ^ 2 / ((m : ℝ) + 2) ^ 2 := by
    have : 0 < a - b := by linarith
    positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show 1 - (a - b) ^ 2 / ((m : ℝ) + 2) ^ 2 < 1 by
    linarith)
  exact ⟨k, (toThreeMessagePerfect_soundness V a ha0 ha1 k hV hba.le).trans hk.le⟩

end Composition

end Cslib.Quantum
