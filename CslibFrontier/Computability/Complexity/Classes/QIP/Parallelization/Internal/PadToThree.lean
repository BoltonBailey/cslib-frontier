/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.UnitaryHelpers

/-!
# Internal Exact Padding of 1- and 2-Message QIP Verifiers to 3 Messages

Internal value-preserving padding constructions `padOneToThreeVerifier` and `padTwoToThreeVerifier`
used by `Cslib.Quantum.compressToThreeVerifier` for the base cases `m ∈ {1, 2}`. This module is
imported privately by `CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization`.
-/

public section

namespace Cslib.Quantum.Parallelization.Internal

open Finset Matrix
open scoped Kronecker InnerProductSpace

universe u

variable {VReg MReg : Type u} {PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-! ### Padding a 1-message verifier to 3 messages -/

/-- Pad a `1`-message verifier to `3` messages by appending an identity final step. -/
@[expose] noncomputable def padOneToThreeVerifier (V : QIPVerifier 1 VReg MReg) :
    QIPVerifier 3 VReg MReg where
  v0 := V.v0
  m0 := V.m0
  acc := V.acc
  step t := if t.val = 0 then V.step ⟨0, Nat.succ_pos _⟩ else 1

private theorem padOneToThreeVerifier_acceptProb_eq (V : QIPVerifier 1 VReg MReg)
    (Q : UnitaryProver (padOneToThreeVerifier V) PReg)
    (P : UnitaryProver V PReg) (hinit : Q.initState = P.initState) :
    Q.acceptProb = P.acceptProb := by
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  have h0 : Q.stateAfter 0 (Nat.zero_le _) = P.stateAfter 0 le_rfl := by
    simp only [UnitaryProver.stateAfter, UnitaryProver.initVec, padOneToThreeVerifier, ↓reduceIte,
      hinit]
  have h1 : Q.stateAfter 1 le_rfl =
      unitaryEquiv (unitaryRight (Q.turn ⟨0, by omega⟩)) (P.stateAfter 0 le_rfl) := by
    change Q.stateAfter (0 + 1) le_rfl = _
    conv_lhs => rw [UnitaryProver.stateAfter]
    rw [h0, show (padOneToThreeVerifier V).step ⟨1, by omega⟩ = 1 from
      rfl, unitaryLeft_one, unitaryEquiv_one]
  change acceptProbVec V.acc (Q.stateAfter 1 le_rfl) = acceptProbVec V.acc (P.stateAfter 0 le_rfl)
  rw [h1, acceptProbVec_unitaryRight]

/-- Every prover for `V` lifts with identical acceptance probability to
`padOneToThreeVerifier V`. -/
theorem padOneToThreeVerifier_prover_to (V : QIPVerifier 1 VReg MReg)
    (P : UnitaryProver V PReg) :
    ∃ Q : UnitaryProver (padOneToThreeVerifier V) PReg, Q.acceptProb = P.acceptProb :=
  ⟨⟨P.p0, P.initState, P.norm_initState, fun _ => 1⟩,
    padOneToThreeVerifier_acceptProb_eq V _ P rfl⟩

/-- `padOneToThreeVerifier` preserves `qipUnitaryValue` exactly. -/
theorem padOneToThreeVerifier_value (V : QIPVerifier 1 VReg MReg) :
    qipUnitaryValue (padOneToThreeVerifier V) = qipUnitaryValue V := by
  refine le_antisymm ((qipUnitaryValue_le_iff _).mpr fun d Q => ?_)
    ((qipUnitaryValue_le_iff _).mpr fun d P => ?_)
  · let P : UnitaryProver V (Fin (d + 1)) :=
      ⟨Q.p0, Q.initState, Q.norm_initState, fun t => Fin.elim0 t⟩
    exact (padOneToThreeVerifier_acceptProb_eq V Q P rfl) ▸ acceptProb_le_qipUnitaryValue V P
  · obtain ⟨Q, hQ⟩ := padOneToThreeVerifier_prover_to V P
    exact hQ ▸ acceptProb_le_qipUnitaryValue (padOneToThreeVerifier V) Q

/-! ### Padding a 2-message verifier to 3 messages -/

private def padTwoSwapEquiv (VReg MReg : Type*) :
    (VReg × MReg) × MReg ≃ (VReg × MReg) × MReg :=
  Function.Involutive.toPerm (fun ((v, tm), mm) => ((v, mm), tm)) (fun _ => rfl)

private def padTwoVMToTrash (VReg MReg : Type*) :
    (VReg × MReg) × MReg ≃ MReg × (VReg × MReg) :=
  ⟨fun ((v, tm), mm) => (tm, (v, mm)), fun (tm, (v, mm)) => ((v, tm), mm), fun _ => rfl,
   fun _ => rfl⟩

private noncomputable def padTwoLiftVM (U : unitaryGroup (VReg × MReg) ℂ) :
    unitaryGroup ((VReg × MReg) × MReg) ℂ :=
  reindexUnitary (padTwoVMToTrash VReg MReg).symm (kronUnitary (1 : unitaryGroup MReg ℂ) U)

/-- Pad a `2`-message verifier to `3` messages by swapping the prover's initial message into a
discarded ancilla `trash_m` and running `V` on `(v, msg_m)`. -/
noncomputable def padTwoToThreeVerifier (V : QIPVerifier 2 VReg MReg) :
    QIPVerifier 3 (VReg × MReg) MReg where
  v0 := (V.v0, V.m0)
  m0 := V.m0
  acc := univ.filter fun s => s.1 ∈ V.acc
  step t :=
    if t.val = 0 then
      padTwoLiftVM (V.step ⟨0, Nat.succ_pos _⟩) * permUnitary (padTwoSwapEquiv VReg MReg)
    else
      padTwoLiftVM (V.step ⟨1, by omega⟩)

/-- Initial private state of `padTwoToThreeVerifier V`. -/
theorem padTwoToThreeVerifier_v0 (V : QIPVerifier 2 VReg MReg) :
    (padTwoToThreeVerifier V).v0 = (V.v0, V.m0) := by rfl

/-- Initial message state of `padTwoToThreeVerifier V`. -/
theorem padTwoToThreeVerifier_m0 (V : QIPVerifier 2 VReg MReg) :
    (padTwoToThreeVerifier V).m0 = V.m0 := by rfl

/-- Accepting basis states of `padTwoToThreeVerifier V` match `V.acc` on the first coordinate. -/
theorem mem_padTwoToThreeVerifier_acc (V : QIPVerifier 2 VReg MReg) (v : VReg) (tm : MReg) :
    (v, tm) ∈ (padTwoToThreeVerifier V).acc ↔ v ∈ V.acc := by
  simp [padTwoToThreeVerifier]

private theorem padTwoLiftVM_apply (U : unitaryGroup (VReg × MReg) ℂ)
    (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    (padTwoLiftVM U : Matrix ((VReg × MReg) × MReg) ((VReg × MReg) × MReg) ℂ)
        ((v, tm), mm) ((v', tm'), mm') =
      if tm = tm' then (U : Matrix _ _ ℂ) (v, mm) (v', mm') else 0 := by
  simp only [padTwoLiftVM, reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one,
    submatrix_apply, Equiv.symm_symm, padTwoVMToTrash, Equiv.coe_fn_mk, kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- Matrix entries of step `0` of `padTwoToThreeVerifier V`. -/
theorem padTwoToThreeVerifier_step_zero_apply (V : QIPVerifier 2 VReg MReg)
    (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    ((padTwoToThreeVerifier V).step ⟨0, Nat.succ_pos _⟩ :
        Matrix ((VReg × MReg) × MReg) ((VReg × MReg) × MReg) ℂ)
        ((v, tm), mm) ((v', tm'), mm') =
      if tm = mm' then (V.step ⟨0, Nat.succ_pos _⟩ : Matrix _ _ ℂ) (v, mm) (v', tm') else 0 := by
  change (padTwoLiftVM (V.step ⟨0, Nat.succ_pos _⟩) *
      permUnitary (padTwoSwapEquiv VReg MReg) : Matrix _ _ ℂ) ((v, tm), mm) ((v', tm'), mm') = _
  rw [mul_permUnitary_apply]
  exact padTwoLiftVM_apply (V.step ⟨0, Nat.succ_pos _⟩) v tm mm v' mm' tm'

/-- Matrix entries of step `1` of `padTwoToThreeVerifier V`. -/
theorem padTwoToThreeVerifier_step_one_apply (V : QIPVerifier 2 VReg MReg)
    (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    ((padTwoToThreeVerifier V).step ⟨1, by omega⟩ :
        Matrix ((VReg × MReg) × MReg) ((VReg × MReg) × MReg) ℂ)
        ((v, tm), mm) ((v', tm'), mm') =
      if tm = tm' then (V.step ⟨1, by omega⟩ : Matrix _ _ ℂ) (v, mm) (v', mm') else 0 :=
  padTwoLiftVM_apply (V.step ⟨1, by omega⟩) v tm mm v' tm' mm'

private def padTwoStateEquiv (VReg MReg PReg : Type*) :
    ((VReg × MReg) × MReg) × PReg ≃ (VReg × MReg) × (MReg × PReg) :=
  ⟨fun (((v, tm), mm), p) => ((v, mm), (tm, p)),
   fun ((v, mm), (tm, p)) => (((v, tm), mm), p), fun _ => rfl, fun _ => rfl⟩

private def padTwoMPToTrash (MReg PReg : Type*) :
    MReg × (MReg × PReg) ≃ MReg × (MReg × PReg) :=
  Function.Involutive.toPerm (fun (mm, (tm, p)) => (tm, (mm, p))) (fun _ => rfl)

private def padTwoTrashFiberEquiv (VReg MReg PReg : Type*) :
    MReg × ((VReg × MReg) × PReg) ≃ (VReg × MReg) × (MReg × PReg) :=
  ⟨fun (tm, ((v, mm), p)) => ((v, mm), (tm, p)),
   fun ((v, mm), (tm, p)) => (tm, ((v, mm), p)), fun _ => rfl, fun _ => rfl⟩

private theorem padTwo_reindex_unitaryLeft (U : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ (((VReg × MReg) × MReg) × PReg)) :
    reindexVec (padTwoStateEquiv VReg MReg PReg)
        (unitaryEquiv (unitaryLeft (τ := PReg) (padTwoLiftVM U)) ψ) =
      unitaryEquiv (unitaryLeft (τ := MReg × PReg) U)
        (reindexVec (padTwoStateEquiv VReg MReg PReg) ψ) :=
  reindexVec_unitaryEquiv_eq (padTwoStateEquiv VReg MReg PReg) _ _ (fun ⟨⟨⟨v₁, t₁⟩, m₁⟩, p₁⟩
      ⟨⟨⟨v₂, t₂⟩, m₂⟩, p₂⟩ => by
    simp only [padTwoStateEquiv, Equiv.coe_fn_mk, unitaryLeft_apply, padTwoLiftVM_apply,
      Prod.mk.injEq]
    by_cases ht : t₁ = t₂ <;> by_cases hp : p₁ = p₂ <;> simp [ht, hp]) ψ

private theorem padTwo_reindex_unitaryRight (U : unitaryGroup (MReg × PReg) ℂ)
    (ψ : EuclideanSpace ℂ (((VReg × MReg) × MReg) × PReg)) :
    reindexVec (padTwoStateEquiv VReg MReg PReg)
        (unitaryEquiv (unitaryRight (ι := VReg × MReg) U) ψ) =
      unitaryEquiv
        (unitaryRight (ι := VReg)
          (reindexUnitary (padTwoMPToTrash MReg PReg).symm
            (kronUnitary (1 : unitaryGroup MReg ℂ) U)))
        (reindexVec (padTwoStateEquiv VReg MReg PReg) ψ) :=
  reindexVec_unitaryEquiv_eq (padTwoStateEquiv VReg MReg PReg) _ _ (fun ⟨⟨⟨v₁, t₁⟩, m₁⟩, p₁⟩
      ⟨⟨⟨v₂, t₂⟩, m₂⟩, p₂⟩ => by
    simp only [padTwoStateEquiv, padTwoMPToTrash, Function.Involutive.toPerm, Equiv.coe_fn_mk,
      unitaryRight_apply, reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one,
      submatrix_apply, Equiv.symm_symm, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hv : v₁ = v₂ <;> by_cases ht : t₁ = t₂ <;> simp [hv, ht]) ψ

private theorem padTwo_reindex_finalState (V : QIPVerifier 2 VReg MReg)
    (Q : UnitaryProver (padTwoToThreeVerifier V) PReg) :
    reindexVec (padTwoStateEquiv VReg MReg PReg) Q.finalState =
      unitaryEquiv (unitaryLeft (τ := MReg × PReg) (V.step ⟨1, by omega⟩))
        (unitaryEquiv
          (unitaryRight (ι := VReg)
            (reindexUnitary (padTwoMPToTrash MReg PReg).symm
              (kronUnitary (1 : unitaryGroup MReg ℂ) (Q.turn ⟨0, by omega⟩))))
          (unitaryEquiv (unitaryLeft (τ := MReg × PReg) (V.step ⟨0, Nat.succ_pos _⟩))
            (prodState (ket (V.v0, V.m0)) Q.initState))) := by
  have hswap :
      reindexVec (padTwoStateEquiv VReg MReg PReg)
          (unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (padTwoSwapEquiv VReg MReg)))
            Q.initVec) =
        prodState (ket (V.v0, V.m0)) Q.initState := by
    ext ⟨⟨v, mm⟩, ⟨tm, p⟩⟩
    simp only [reindexVec_apply, padTwoStateEquiv, Equiv.coe_fn_symm_mk]
    rw [unitaryEquiv_unitaryLeft_permUnitary_apply]
    simp only [padTwoSwapEquiv, Function.Involutive.toPerm, Equiv.coe_fn_symm_mk,
      UnitaryProver.initVec, padTwoToThreeVerifier, ↓reduceIte, reindexVec_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, prodState_apply, ket_apply, Prod.mk.injEq]
  change reindexVec (padTwoStateEquiv VReg MReg PReg) (Q.stateAfter (0 + 1) le_rfl) = _
  rw [UnitaryProver.stateAfter,
    show (padTwoToThreeVerifier V).step ⟨1, by omega⟩ = padTwoLiftVM (V.step ⟨1, by omega⟩)
      from rfl,
    padTwo_reindex_unitaryLeft, padTwo_reindex_unitaryRight, UnitaryProver.stateAfter,
    show (padTwoToThreeVerifier V).step ⟨0, Nat.succ_pos _⟩ =
      padTwoLiftVM (V.step ⟨0, Nat.succ_pos _⟩) * permUnitary (padTwoSwapEquiv VReg MReg) from rfl,
    unitaryLeft_mul, unitaryEquiv_mul, padTwo_reindex_unitaryLeft, hswap]

private theorem padTwo_acceptProb_eq_reindex (V : QIPVerifier 2 VReg MReg)
    (Q : UnitaryProver (padTwoToThreeVerifier V) PReg) :
    Q.acceptProb =
      acceptProbVec V.acc (reindexVec (padTwoStateEquiv VReg MReg PReg) Q.finalState) := by
  unfold UnitaryProver.acceptProb acceptProbVec
  rw [measureProb_reindexVec]
  congr 1
  ext ⟨⟨⟨v, tm⟩, mm⟩, p⟩
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [padTwoStateEquiv, padTwoToThreeVerifier]

/-- Every prover for `V` lifts with identical acceptance probability to
`padTwoToThreeVerifier V`. -/
theorem padTwoToThreeVerifier_prover_to (V : QIPVerifier 2 VReg MReg)
    (P : UnitaryProver V PReg) :
    ∃ Q : UnitaryProver (padTwoToThreeVerifier V) PReg, Q.acceptProb = P.acceptProb := by
  let Q : UnitaryProver (padTwoToThreeVerifier V) PReg :=
    ⟨P.p0, ket (V.m0, P.p0), norm_ket _, P.turn⟩
  refine ⟨Q, ?_⟩
  let e := padTwoTrashFiberEquiv VReg MReg PReg
  let emb (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) := reindexVec e (prodState (ket V.m0) w)
  have hL (U : unitaryGroup (VReg × MReg) ℂ) (w) :
      unitaryEquiv (unitaryLeft (τ := MReg × PReg) U) (emb w) =
        emb (unitaryEquiv (unitaryLeft (τ := PReg) U) w) :=
    unitaryEquiv_reindexVec_prodState_ket e V.m0 _ _ (fun tm' ⟨⟨v', mm'⟩, p'⟩ ⟨⟨v, mm⟩, p⟩ => by
      simp only [e, padTwoTrashFiberEquiv, Equiv.coe_fn_mk, unitaryLeft_apply, Prod.mk.injEq]
      by_cases ht : tm' = V.m0 <;> by_cases hp : p' = p <;> simp [ht, hp]) w
  have hR (U : unitaryGroup (MReg × PReg) ℂ) (w) :
      unitaryEquiv (unitaryRight (ι := VReg) (reindexUnitary (padTwoMPToTrash MReg PReg).symm
          (kronUnitary (1 : unitaryGroup MReg ℂ) U))) (emb w) =
        emb (unitaryEquiv (unitaryRight (ι := VReg) U) w) :=
    unitaryEquiv_reindexVec_prodState_ket e V.m0 _ _ (fun tm' ⟨⟨v', mm'⟩, p'⟩ ⟨⟨v, mm⟩, p⟩ => by
      simp only [e, padTwoTrashFiberEquiv, padTwoMPToTrash, Function.Involutive.toPerm,
        Equiv.coe_fn_mk, unitaryRight_apply, reindexUnitary_coe, kronUnitary_coe,
        OneMemClass.coe_one, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply,
        Matrix.one_apply]
      by_cases hv : v' = v <;> by_cases ht : tm' = V.m0 <;> simp [hv, ht]) w
  have hinit : prodState (ket (V.v0, V.m0)) Q.initState = emb P.initVec := by
    ext ⟨⟨v, mm⟩, ⟨tm, p⟩⟩
    simp only [Q, emb, e, prodState_apply, ket_apply, reindexVec_apply, padTwoTrashFiberEquiv,
      Equiv.coe_fn_symm_mk, UnitaryProver.initVec, show (2 : ℕ) % 2 ≠ 1 by omega, ↓reduceIte,
      Prod.mk.injEq]
    by_cases hv : v = V.v0 <;> by_cases hm : mm = V.m0 <;> by_cases ht : tm = V.m0 <;>
      by_cases hp : p = P.p0 <;> simp [hv, hm, ht, hp]
  rw [padTwo_acceptProb_eq_reindex, padTwo_reindex_finalState, hinit, hL, hR, hL]
  unfold UnitaryProver.acceptProb UnitaryProver.finalState acceptProbVec
  rw [measureProb_reindexVec, measureProb_prodState_ket]
  rfl

private theorem padTwoToThreeVerifier_prover_from (V : QIPVerifier 2 VReg MReg)
    (Q : UnitaryProver (padTwoToThreeVerifier V) PReg) :
    ∃ P : UnitaryProver V (MReg × PReg), P.acceptProb = Q.acceptProb := by
  let p0 : MReg × PReg := (V.m0, Q.p0)
  obtain ⟨U_prep, hU_prep⟩ := exists_unitary_ket_eq p0 Q.norm_initState
  let liftQ0 : unitaryGroup (MReg × (MReg × PReg)) ℂ :=
    reindexUnitary (padTwoMPToTrash MReg PReg).symm
      (kronUnitary (1 : unitaryGroup MReg ℂ) (Q.turn ⟨0, by omega⟩))
  let P : UnitaryProver V (MReg × PReg) :=
    ⟨p0, ket (V.m0, p0), norm_ket _, fun _ => liftQ0 * kronUnitary 1 U_prep⟩
  refine ⟨P, ?_⟩
  rw [padTwo_acceptProb_eq_reindex]
  unfold UnitaryProver.acceptProb
  congr 1
  rw [padTwo_reindex_finalState]
  change P.stateAfter (0 + 1) le_rfl = _
  rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter,
    show P.initVec = ket ((V.v0, V.m0), p0) by
      simp only [UnitaryProver.initVec, show (2 : ℕ) % 2 ≠ 1 by omega, ↓reduceIte, P]]
  simp only [P, liftQ0, unitaryRight_mul, unitaryEquiv_mul,
    unitaryEquiv_unitaryRight_one_comm_left, unitaryEquiv_unitaryRight_one_ket, hU_prep]

/-- `padTwoToThreeVerifier` preserves `qipUnitaryValue` exactly. -/
theorem padTwoToThreeVerifier_value (V : QIPVerifier 2 VReg MReg) :
    qipUnitaryValue (padTwoToThreeVerifier V) = qipUnitaryValue V := by
  refine le_antisymm ((qipUnitaryValue_le_iff _).mpr fun d Q => ?_)
    ((qipUnitaryValue_le_iff _).mpr fun d P => ?_)
  · have : Nonempty (MReg × Fin (d + 1)) := ⟨(V.m0, Q.p0)⟩
    obtain ⟨P, hP⟩ := padTwoToThreeVerifier_prover_from V Q
    exact hP ▸ acceptProb_le_qipUnitaryValue V P
  · obtain ⟨Q, hQ⟩ := padTwoToThreeVerifier_prover_to V P
    exact hQ ▸ acceptProb_le_qipUnitaryValue (padTwoToThreeVerifier V) Q

end Cslib.Quantum.Parallelization.Internal
