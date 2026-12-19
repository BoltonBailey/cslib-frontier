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
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.UnitaryHelpers

/-!
# Single-Step Kitaev–Watrous Round Halving for Finite-Dimensional QIP

Defines the single-instance finite-dimensional round-halving verifier `Cslib.Quantum.halveVerifier`
reducing an `m`-message verifier (`4 ≤ m`) to a `halveMessages m`-message verifier, characterizes
its initial registers, accepting set, and step-unitary matrix entries, and proves its completeness
`(1 + c) / 2` and soundness `(1 + √s) / 2`.

## Main definitions

* `Cslib.Quantum.halveVerifier`: single-instance finite-dimensional round-halving step for
  `4 ≤ m`.

## Main results

* `Cslib.Quantum.halveVerifier_v0`, `Cslib.Quantum.halveVerifier_m0`,
  `Cslib.Quantum.mem_halveVerifier_acc`: initial registers and accepting set of `halveVerifier`.
* `Cslib.Quantum.halveVerifier_step_zero_apply`, `Cslib.Quantum.halveVerifier_step_succ_apply`:
  explicit matrix entries of the verifier steps.
* `Cslib.Quantum.halveVerifier_completeness`, `Cslib.Quantum.halveVerifier_soundness`:
  completeness `(1 + c) / 2` and soundness `(1 + √s) / 2` for one halving step.
-/

public section

namespace Cslib.Quantum

open Finset Matrix Parallelization.Internal
open scoped Kronecker InnerProductSpace Parallelization.Internal

section HalvingVerifier

variable {m : ℕ} {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-! ### Verifier construction and step matrix entries -/

private def halveVMToCoin (VReg MReg : Type*) :
    HalveVReg VReg × HalveMReg VReg MReg ≃
      Bool × ((Bool × Bool × Bool × VReg) × (VReg × MReg)) :=
  ⟨fun ((coin, ok, tb, v), (mb, mv, mm)) => (coin, ((ok, tb, mb, mv), (v, mm))),
   fun (coin, ((ok, tb, mb, mv), (v, mm))) => ((coin, ok, tb, v), (mb, mv, mm)),
   fun _ => rfl, fun _ => rfl⟩

private def halveSwapEquiv (VReg MReg : Type*) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg :=
  Function.Involutive.toPerm
    (fun ((coin, ok, tb, v), (mb, mv, mm)) => ((coin, ok, mb, mv), (tb, v, mm)))
    (fun _ => rfl)

private def halveXorCoinEquiv (VReg MReg : Type*) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg :=
  Function.Involutive.toPerm
    (fun ((coin, ok, tb, v), (mb, mv, mm)) => ((coin, ok, tb, v), (xor mb coin, mv, mm)))
    (fun ((coin, _, _, _), (mb, _, _)) => by cases coin <;> cases mb <;> rfl)

private def halveCheckInitEquiv (V : QIPVerifier m VReg MReg) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg :=
  Function.Involutive.toPerm
    (fun ((coin, ok, tb, v), (mb, mv, mm)) =>
      ((coin, xor ok ((!coin) && decide (v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))), tb, v),
        (mb, mv, mm)))
    (fun ((coin, ok, _, v), (_, _, mm)) => by
      dsimp only
      cases ok <;> cases ((!coin) && decide (v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))) <;> rfl)

private def halveCheckAccEquiv (V : QIPVerifier m VReg MReg) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg :=
  Function.Involutive.toPerm
    (fun ((coin, ok, tb, v), (mb, mv, mm)) =>
      ((coin, xor ok (coin && decide (v ∈ V.acc)), tb, v), (mb, mv, mm)))
    (fun ((coin, ok, _, v), (_, _, _)) => by
      dsimp only
      cases ok <;> cases (coin && decide (v ∈ V.acc)) <;> rfl)

private noncomputable def hadamardBool : unitaryGroup Bool ℂ :=
  ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

private noncomputable def halveCtrlStep (U0 U1 : unitaryGroup (VReg × MReg) ℂ) :
    unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ :=
  reindexUnitary (halveVMToCoin VReg MReg).symm
    (boolCtrlUnitary (kronUnitary 1 U0) (kronUnitary 1 U1))

private noncomputable def halveStep0 (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ :=
  permUnitary (halveXorCoinEquiv VReg MReg) *
    halveCtrlStep 1 (V.step ⟨(m / 2) / 2, by omega⟩) *
    permUnitary (halveSwapEquiv VReg MReg) *
    reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1)

private noncomputable def halveStepSucc (V : QIPVerifier m VReg MReg)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ halveMessages m / 2) :
    unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ :=
  let mid := (m / 2) / 2
  let r' := halveMessages m / 2
  let uFalse : unitaryGroup (VReg × MReg) ℂ :=
    if hlt : j ≤ mid then star (V.step ⟨mid - j, by omega⟩) else 1
  let uTrue : unitaryGroup (VReg × MReg) ℂ :=
    V.step ⟨mid + j, by grind⟩
  let base := halveCtrlStep uFalse uTrue
  let withInit := if j = mid then permUnitary (halveCheckInitEquiv V) * base else base
  if j = r' then permUnitary (halveCheckAccEquiv V) * withInit else withInit

private def halveVRegOk : HalveVReg VReg → Bool := fun (_, ok, _, _) => ok

/-- Single-instance finite-dimensional round-halving verifier (an iterated-halving step toward
#12378, distinct from the direct Figure 3 construction of [KitaevWatrous2000] §4): reduces a fixed
`m`-message verifier (`4 ≤ m`) to a `halveMessages m`-message verifier. -/
noncomputable def halveVerifier (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    QIPVerifier (halveMessages m) (HalveVReg VReg) (HalveMReg VReg MReg) where
  v0 := (false, false, false, V.v0)
  m0 := (false, V.v0, V.m0)
  acc := univ.filter fun s => halveVRegOk s = true
  step t :=
    if h0 : t.val = 0 then
      halveStep0 V hm
    else
      halveStepSucc V t.val (by omega) (by omega)

/-- Initial private state of `halveVerifier`. -/
@[simp] theorem halveVerifier_v0 (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    (halveVerifier V hm).v0 = (false, false, false, V.v0) := by rfl

/-- Initial message state of `halveVerifier`. -/
@[simp] theorem halveVerifier_m0 (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    (halveVerifier V hm).m0 = (false, V.v0, V.m0) := by rfl

/-- Accepting basis states of `halveVerifier` are those with `ok = true`. -/
@[simp] theorem mem_halveVerifier_acc (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (coin ok tb : Bool) (v : VReg) :
    ((coin, ok, tb, v) : HalveVReg VReg) ∈ (halveVerifier V hm).acc ↔ ok = true := by
  let s : HalveVReg VReg := (coin, ok, tb, v)
  change s ∈ univ.filter (fun s : HalveVReg VReg => halveVRegOk s = true) ↔ ok = true
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ s, h⟩⟩

omit [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg] in
private theorem halveVMToCoin_apply (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg)
    (mm : MReg) :
    halveVMToCoin VReg MReg ((coin, ok, tb, v), (mb, mv, mm)) =
      (coin, ((ok, tb, mb, mv), (v, mm))) := rfl

private theorem halveCtrlStep_apply (U0 U1 : unitaryGroup (VReg × MReg) ℂ)
    (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg) (mm : MReg)
    (coin' ok' tb' : Bool) (v' : VReg) (mb' : Bool) (mv' : VReg) (mm' : MReg) :
    (halveCtrlStep U0 U1 :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
      ((coin, ok, tb, v), (mb, mv, mm))
      ((coin', ok', tb', v'), (mb', mv', mm')) =
    if coin = coin' ∧ ok = ok' ∧ tb = tb' ∧ mb = mb' ∧ mv = mv' then
      ((if coin then U1 else U0 : unitaryGroup (VReg × MReg) ℂ) : Matrix _ _ ℂ)
        (v, mm) (v', mm')
    else 0 := by
  simp only [halveCtrlStep, reindexUnitary_coe, submatrix_apply, Equiv.symm_symm,
    halveVMToCoin_apply, boolCtrlUnitary_apply]
  cases coin <;> cases coin' <;>
    by_cases hok : ok = ok' <;> by_cases htb : tb = tb' <;>
    by_cases hmb : mb = mb' <;> by_cases hmv : mv = mv' <;>
    simp [kronUnitary_coe, kroneckerMap_apply, hok, htb, hmb, hmv]

/-- Matrix entries of step `0` of `halveVerifier V hm` in terms of `V.step ((m / 2) / 2)`. -/
theorem halveVerifier_step_zero_apply (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg) (mm : MReg)
    (coin' ok' tb' : Bool) (v' : VReg) (mb' : Bool) (mv' : VReg) (mm' : MReg) :
    ((halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
      ((coin, ok, tb, v), (mb, mv, mm))
      ((coin', ok', tb', v'), (mb', mv', mm')) =
    if ok = ok' ∧ tb = mb' ∧ mb = xor tb' coin ∧ mv = v' then
      Gate.hadamardMatrix coin coin' *
        ((if coin then V.step ⟨(m / 2) / 2, by omega⟩ else 1 :
            unitaryGroup (VReg × MReg) ℂ) : Matrix _ _ ℂ) (v, mm) (mv', mm')
    else 0 := by
  have hstep0 : (halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ = halveStep0 V hm := by
    simp [halveVerifier]
  let C := halveCtrlStep (VReg := VReg) (MReg := MReg) 1 (V.step ⟨(m / 2) / 2, by omega⟩)
  let H := reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1)
  let y : HalveVReg VReg × HalveMReg VReg MReg := ((coin, ok, tb, v), (xor mb coin, mv, mm))
  let x : HalveVReg VReg × HalveMReg VReg MReg := ((coin', ok', tb', v'), (mb', mv', mm'))
  let x₀ : HalveVReg VReg × HalveMReg VReg MReg := ((coin, ok', mb', mv'), (tb', v', mm'))
  rw [hstep0, halveStep0, mul_assoc, mul_assoc, permUnitary_mul_apply]
  change ((C * (permUnitary (halveSwapEquiv VReg MReg) * H) :
      unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ) : Matrix _ _ ℂ) y x = _
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single_of_mem x₀ (mem_univ x₀)]
  · rw [permUnitary_mul_apply]
    let x₁ : HalveVReg VReg × HalveMReg VReg MReg := ((coin, ok', tb', v'), (mb', mv', mm'))
    change (C : Matrix _ _ ℂ) y x₀ * (H : Matrix _ _ ℂ) x₁ x = _
    rw [halveCtrlStep_apply]
    simp only [H, x₁, x, reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one, submatrix_apply,
      Equiv.symm_symm, halveVMToCoin_apply, kroneckerMap_apply, Matrix.one_apply, hadamardBool,
      ↓reduceIte, mul_one, true_and]
    have hxor : xor mb coin = tb' ↔ mb = xor tb' coin := by
      cases mb <;> cases tb' <;> cases coin <;> decide
    simp only [hxor]
    split_ifs <;> ring
  · rintro ⟨⟨cx, okx, tbx, vx⟩, ⟨mbx, mvx, mmx⟩⟩ _ hx
    rw [permUnitary_mul_apply]
    by_cases hcx : coin = cx
    · subst hcx
      let x₁ : HalveVReg VReg × HalveMReg VReg MReg := ((coin, okx, tbx, vx), (mbx, mvx, mmx))
      let x₂ : HalveVReg VReg × HalveMReg VReg MReg := ((coin, okx, mbx, mvx), (tbx, vx, mmx))
      change (C : Matrix _ _ ℂ) y x₁ * (H : Matrix _ _ ℂ) x₂ x = 0
      simp only [H, x₂, x, reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one,
        submatrix_apply, Equiv.symm_symm, halveVMToCoin_apply, kroneckerMap_apply,
        Matrix.one_apply, hadamardBool, Prod.mk.injEq]
      have hneq : ¬ ((okx = ok' ∧ mbx = tb' ∧ tbx = mb' ∧ vx = mv') ∧ mvx = v' ∧ mmx = mm') := by
        rintro ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        exact hx rfl
      simp [hneq]
    · simp [C, y, halveCtrlStep_apply, hcx]

/-- Matrix entries of step `t` (`t ≠ 0`) of `halveVerifier V hm` in terms of `V.step`, `V.v0`,
`V.m0`, and `V.acc`. -/
theorem halveVerifier_step_succ_apply (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (t : Fin (halveMessages m / 2 + 1)) (ht : t.val ≠ 0)
    (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg) (mm : MReg)
    (coin' ok' tb' : Bool) (v' : VReg) (mb' : Bool) (mv' : VReg) (mm' : MReg) :
    ((halveVerifier V hm).step t :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
      ((coin, ok, tb, v), (mb, mv, mm))
      ((coin', ok', tb', v'), (mb', mv', mm')) =
    let flip : Bool :=
      if coin then
        decide (t.val = halveMessages m / 2 ∧ v ∈ V.acc)
      else
        decide (t.val = (m / 2) / 2 ∧ v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))
    let U : unitaryGroup (VReg × MReg) ℂ :=
      if coin then
        V.step ⟨(m / 2) / 2 + t.val, by have := t.isLt; unfold halveMessages at this; omega⟩
      else if hlt : t.val ≤ (m / 2) / 2 then
        star (V.step ⟨(m / 2) / 2 - t.val, by omega⟩)
      else 1
    if coin = coin' ∧ ok = xor ok' flip ∧ tb = tb' ∧ mb = mb' ∧ mv = mv' then
      (U : Matrix _ _ ℂ) (v, mm) (v', mm')
    else 0 := by
  have hstep : (halveVerifier V hm).step t = halveStepSucc V t.val (by omega) (by omega) := by
    unfold halveVerifier
    exact dite_eq_right ht
  rw [hstep, halveStepSucc]
  dsimp only
  set a : Bool := decide (t.val = halveMessages m / 2 ∧ v ∈ V.acc)
  set b : Bool := decide (t.val = (m / 2) / 2 ∧ v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))
  set ok₁ : Bool := xor ok (coin && a)
  set ok₂ : Bool := xor ok₁ ((!coin) && b)
  have h1 : (if t.val = halveMessages m / 2 then
      (halveCheckAccEquiv V).symm ((coin, ok, tb, v), (mb, mv, mm))
      else ((coin, ok, tb, v), (mb, mv, mm))) =
      (((coin, ok₁, tb, v), (mb, mv, mm)) : HalveVReg VReg × HalveMReg VReg MReg) := by
    by_cases h : t.val = halveMessages m / 2 <;>
      simp [h, halveCheckAccEquiv, Function.Involutive.toPerm, ok₁, a]
  have h2 : (if t.val = (m / 2) / 2 then
      (halveCheckInitEquiv V).symm ((coin, ok₁, tb, v), (mb, mv, mm))
      else ((coin, ok₁, tb, v), (mb, mv, mm))) =
      (((coin, ok₂, tb, v), (mb, mv, mm)) : HalveVReg VReg × HalveMReg VReg MReg) := by
    by_cases h : t.val = (m / 2) / 2 <;>
      simp [h, halveCheckInitEquiv, Function.Involutive.toPerm, ok₂, b]
  rw [permUnitary_ite_mul_apply, permUnitary_ite_mul_apply, h1, h2, halveCtrlStep_apply]
  have hxor : xor (xor ok (coin && a)) ((!coin) && b) = ok' ↔
      ok = xor ok' (if coin then a else b) := by
    cases coin <;> cases ok <;> cases ok' <;> cases a <;> cases b <;> decide
  simp only [ok₂, ok₁, hxor]

/-! ### Two-branch state decomposition -/

private abbrev HalvePBig (VReg PReg : Type*) := Bool × Bool × VReg × PReg

private def halveMPToTrash (VReg MReg PReg : Type*) :
    MReg × HalvePBig VReg PReg ≃ Bool × (HalveMReg VReg MReg × PReg) :=
  ⟨fun (mm, (tb, mb, mv, p)) => (tb, ((mb, mv, mm), p)),
   fun (tb, ((mb, mv, mm), p)) => (mm, (tb, mb, mv, p)), fun _ => rfl, fun _ => rfl⟩

private noncomputable def liftTurnQ (U : unitaryGroup (HalveMReg VReg MReg × PReg) ℂ) :
    unitaryGroup (MReg × HalvePBig VReg PReg) ℂ :=
  reindexUnitary (halveMPToTrash VReg MReg PReg).symm (kronUnitary (1 : unitaryGroup Bool ℂ) U)

private def flipMsgBPBigEquiv (VReg PReg : Type*) :
    HalvePBig VReg PReg ≃ HalvePBig VReg PReg :=
  Function.Involutive.toPerm (fun (tb, mb, mv, p) => (tb, !mb, mv, p))
    (fun (_, mb, _, _) => by cases mb <;> rfl)

private noncomputable def flipMsgB : unitaryGroup (MReg × HalvePBig VReg PReg) ℂ :=
  kronUnitary (1 : unitaryGroup MReg ℂ) (permUnitary (flipMsgBPBigEquiv VReg PReg))

private def halveMidEquiv (VReg MReg PReg : Type*) :
    (Bool × VReg) × (HalveMReg VReg MReg × PReg) ≃ (VReg × MReg) × HalvePBig VReg PReg :=
  ⟨fun ((mb, mv), ((tb, v, mm), p)) => ((v, mm), (tb, mb, mv, p)),
   fun ((v, mm), (tb, mb, mv, p)) => ((mb, mv), ((tb, v, mm), p)), fun _ => rfl, fun _ => rfl⟩

private noncomputable def halveMidVec {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg) :=
  reindexVec (halveMidEquiv VReg MReg PReg) (prodState (ket (false, V.v0)) Q.initState)

private noncomputable def halveBackState {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    (k : ℕ) → k ≤ (m / 2) / 2 → EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg)
  | 0, _ => halveMidVec Q
  | k + 1, hk =>
      unitaryEquiv (unitaryLeft (star (V.step ⟨(m / 2) / 2 - (k + 1), by omega⟩)))
        (unitaryEquiv (unitaryRight (liftTurnQ (Q.turn ⟨k, by grind⟩)))
          (halveBackState Q k (Nat.le_of_succ_le hk)))

private noncomputable def halveFwdState {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    (k : ℕ) → k ≤ halveMessages m / 2 → EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg)
  | 0, _ =>
      unitaryEquiv (unitaryLeft (V.step ⟨(m / 2) / 2, by omega⟩))
        (unitaryEquiv (unitaryRight flipMsgB) (halveMidVec Q))
  | k + 1, hk =>
      unitaryEquiv (unitaryLeft (V.step ⟨(m / 2) / 2 + (k + 1), by grind⟩))
        (unitaryEquiv (unitaryRight (liftTurnQ (Q.turn ⟨k, hk⟩)))
          (halveFwdState Q k (Nat.le_of_succ_le hk)))

private theorem norm_halveFwdState {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k ≤ halveMessages m / 2), ‖halveFwdState Q k hk‖ = 1
  | 0, _ => by
      simp only [halveFwdState, halveMidVec, LinearIsometryEquiv.norm_map, norm_prodState, norm_ket,
        Q.norm_initState, one_mul]
  | k + 1, hk => by
      simp only [halveFwdState, LinearIsometryEquiv.norm_map,
        norm_halveFwdState Q k (Nat.le_of_succ_le hk)]

private def xorOkEquiv {Z : Type*} (P : Z → Prop) [DecidablePred P] :
    Bool × Z ≃ Bool × Z :=
  Function.Involutive.toPerm (fun (b, z) => (xor b (decide (P z)), z)) fun (b, z) => by
    dsimp only
    cases b <;> cases decide (P z) <;> rfl

private theorem permUnitary_xorOkEquiv_of_false {Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : Z → Prop) [DecidablePred P] (hP : ∀ z, ¬ P z) :
    permUnitary (xorOkEquiv P) = 1 :=
  Subtype.ext <| by
    ext ⟨b₁, z₁⟩ ⟨b₂, z₂⟩
    simp [permUnitary_apply, xorOkEquiv, Matrix.one_apply, hP]

private def halveJointEquiv (VReg MReg PReg : Type*) :
    ((HalveVReg VReg × HalveMReg VReg MReg) × PReg) ≃
      Bool × (Bool × ((VReg × MReg) × HalvePBig VReg PReg)) :=
  ⟨fun (((coin, ok, tb, v), (mb, mv, mm)), p) => (coin, (ok, ((v, mm), (tb, mb, mv, p)))),
   fun (coin, (ok, ((v, mm), (tb, mb, mv, p)))) => (((coin, ok, tb, v), (mb, mv, mm)), p),
   fun _ => rfl, fun _ => rfl⟩

private def mkHV (coin ok tb : Bool) (v : VReg) : HalveVReg VReg := (coin, ok, tb, v)
private def mkHM (mb : Bool) (mv : VReg) (mm : MReg) : HalveMReg VReg MReg := (mb, mv, mm)

omit [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg] in
private theorem halveJointEquiv_symm_apply (coin ok : Bool) (v : VReg) (mm : MReg)
    (tb mb : Bool) (mv : VReg) (p : PReg) :
    (halveJointEquiv VReg MReg PReg).symm (coin, (ok, ((v, mm), (tb, mb, mv, p)))) =
      ((mkHV coin ok tb v, mkHM mb mv mm), p) := rfl

private noncomputable def halveCoinSlice
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) (coin : Bool) :
    EuclideanSpace ℂ (Bool × ((VReg × MReg) × HalvePBig VReg PReg)) :=
  condState coin (reindexVec (halveJointEquiv VReg MReg PReg) ψ)

omit [DecidableEq PReg] in
private theorem acceptProbVec_halve_eq_sum_slices {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) :
    acceptProbVec (halveVerifier V hm).acc ψ =
      measureProb (halveCoinSlice ψ false) (univ.filter fun y => y.1 = true) +
        measureProb (halveCoinSlice ψ true) (univ.filter fun y => y.1 = true) := by
  have h1 : acceptProbVec (halveVerifier V hm).acc ψ =
      measureProb (reindexVec (halveJointEquiv VReg MReg PReg) ψ)
        (univ.filter fun y => y.2.1 = true) := by
    unfold acceptProbVec
    rw [measureProb_reindexVec]
    congr 1
    ext ⟨⟨⟨coin, ok, tb, v⟩, ⟨mb, mv, mm⟩⟩, p⟩
    simp only [mem_filter, mem_univ, true_and]
    exact mem_halveVerifier_acc V hm coin ok tb v
  rw [h1]
  unfold measureProb
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp only [halveCoinSlice, condState_apply]

private theorem halveCoinSlice_unitaryRight (U : unitaryGroup (HalveMReg VReg MReg × PReg) ℂ)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) (coin : Bool) :
    halveCoinSlice (unitaryEquiv (unitaryRight (ι := HalveVReg VReg) U) ψ) coin =
      unitaryEquiv (kronUnitary (1 : unitaryGroup Bool ℂ)
          (unitaryRight (ι := VReg) (liftTurnQ U)))
        (halveCoinSlice ψ coin) :=
  condState_reindexVec_unitaryEquiv (halveJointEquiv VReg MReg PReg) coin _ _
    (fun ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩ c' ⟨ok', ⟨⟨v', mm'⟩, ⟨tb', mb', mv', p'⟩⟩⟩ => by
      simp only [halveJointEquiv_symm_apply, unitaryRight_apply, kronUnitary_coe,
        OneMemClass.coe_one, kroneckerMap_apply, Matrix.one_apply, liftTurnQ, reindexUnitary_coe,
        submatrix_apply, Equiv.symm_symm]
      have hmk : mkHV coin ok tb v = mkHV c' ok' tb' v' ↔
          coin = c' ∧ ok = ok' ∧ tb = tb' ∧ v = v' := by simp [mkHV, HalveVReg]
      have hmp : (halveMPToTrash VReg MReg PReg) (mm, (tb, mb, mv, p)) =
          (tb, (mkHM mb mv mm, p)) := rfl
      have hmp' : (halveMPToTrash VReg MReg PReg) (mm', (tb', mb', mv', p')) =
          (tb', (mkHM mb' mv' mm', p')) := rfl
      simp only [hmp, hmp', hmk]
      by_cases h : c' = coin ∧ ok = ok' ∧ tb = tb' ∧ v = v'
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp
      · by_cases hc : c' = coin
        · subst hc
          by_cases hok : ok = ok' <;> by_cases hv : v = v' <;> simp_all
        · simp [hc, Ne.symm hc]) ψ

private theorem halveCoinSlice_step_succ (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (t : Fin (halveMessages m / 2 + 1)) (ht : t.val ≠ 0) (coin : Bool)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) :
    halveCoinSlice (unitaryEquiv (unitaryLeft ((halveVerifier V hm).step t)) ψ) coin =
      unitaryEquiv
        (permUnitary (xorOkEquiv fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            if coin then t.val = halveMessages m / 2 ∧ z.1.1 ∈ V.acc
            else t.val = (m / 2) / 2 ∧ initSupportPred V z) *
          kronUnitary (1 : unitaryGroup Bool ℂ)
            (unitaryLeft (τ := HalvePBig VReg PReg)
              (if coin then
                V.step ⟨(m / 2) / 2 + t.val, by grind⟩
              else if hlt : t.val ≤ (m / 2) / 2 then
                star (V.step ⟨(m / 2) / 2 - t.val, by omega⟩)
              else 1)))
        (halveCoinSlice ψ coin) :=
  condState_reindexVec_unitaryEquiv (halveJointEquiv VReg MReg PReg) coin _ _
    (fun ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩ c' ⟨ok', ⟨⟨v', mm'⟩, ⟨tb', mb', mv', p'⟩⟩⟩ => by
      simp only [halveJointEquiv_symm_apply, unitaryLeft_apply, permUnitary_mul_apply, xorOkEquiv,
        Function.Involutive.toPerm, Equiv.coe_fn_symm_mk, kronUnitary_coe, OneMemClass.coe_one,
        kroneckerMap_apply, Matrix.one_apply, initSupportPred]
      change (if p = p' then ((halveVerifier V hm).step t :
          Matrix (HalveVReg VReg × HalveMReg VReg MReg)
            (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
          ((coin, ok, tb, v), (mb, mv, mm)) ((c', ok', tb', v'), (mb', mv', mm')) else 0) = _
      rw [halveVerifier_step_succ_apply V hm t ht]
      dsimp only
      have hflip :
          decide (if coin = true then t.val = halveMessages m / 2 ∧ v ∈ V.acc
            else t.val = m / 2 / 2 ∧ v = V.v0 ∧ (m % 2 = 0 → mm = V.m0)) =
          if coin = true then decide (t.val = halveMessages m / 2 ∧ v ∈ V.acc)
          else decide (t.val = m / 2 / 2 ∧ v = V.v0 ∧ (m % 2 = 0 → mm = V.m0)) := by
        cases coin <;> rfl
      rw [hflip]
      set fl : Bool := if coin = true then decide (t.val = halveMessages m / 2 ∧ v ∈ V.acc)
        else decide (t.val = m / 2 / 2 ∧ v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))
      have hxor : (xor ok fl = ok') ↔ (ok = xor ok' fl) := by
        cases ok <;> cases ok' <;> cases fl <;> decide
      simp only [Prod.mk.injEq, hxor]
      by_cases h : c' = coin ∧ ok = xor ok' fl ∧ tb = tb' ∧ mb = mb' ∧ mv = mv' ∧ p = p'
      · rcases h with ⟨rfl, hok, rfl, rfl, rfl, rfl⟩
        simp [hok]
      · by_cases hp : p = p'
        · by_cases hc : c' = coin
          · subst hc hp
            by_cases hok : ok = xor ok' fl <;> simp_all
          · simp [hc, Ne.symm hc]
        · simp [hp]) ψ

private theorem halveCoinSlice_step0 {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    halveCoinSlice (Q.stateAfter 0 (Nat.zero_le _)) false =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false) (halveBackState Q 0 (Nat.zero_le _)) ∧
    halveCoinSlice (Q.stateAfter 0 (Nat.zero_le _)) true =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false) (halveFwdState Q 0 (Nat.zero_le _)) := by
  let eM : Bool × (VReg × MReg) ≃ HalveMReg VReg MReg :=
    ⟨fun (b, (v, mm)) => mkHM b v mm, fun (b, v, mm) => (b, (v, mm)), fun _ => rfl, fun _ => rfl⟩
  have hslice (c ok : Bool) (v : VReg) (mm : MReg) (tb mb : Bool) (mv : VReg) (p : PReg) :
      (halveCoinSlice (Q.stateAfter 0 (Nat.zero_le _)) c).ofLp (ok, ((v, mm), (tb, mb, mv, p))) =
        if ok = false ∧ mb = c ∧ mv = V.v0 then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ vm' : VReg × MReg,
            ((if c then V.step ⟨(m / 2) / 2, by omega⟩ else 1 :
                unitaryGroup (VReg × MReg) ℂ) : Matrix _ _ ℂ) (v, mm) vm' *
              Q.initState.ofLp (mkHM tb vm'.1 vm'.2, p)
        else 0 := by
    have hinit (hv' : HalveVReg VReg) (hm' : HalveMReg VReg MReg) :
        Q.initVec.ofLp ((hv', hm'), p) =
          if hv' = mkHV false false false V.v0 then Q.initState.ofLp (hm', p) else 0 := by
      simp only [UnitaryProver.initVec, halveMessages_mod_two, ↓reduceIte, reindexVec_apply,
        Equiv.symm_symm, Equiv.prodAssoc_apply, prodState_apply]
      change (ket (mkHV false false false V.v0)).ofLp hv' * _ = _
      rw [ket_apply]
      split_ifs <;> simp
    simp only [halveCoinSlice, condState_apply, reindexVec_apply, halveJointEquiv_symm_apply,
      UnitaryProver.stateAfter]
    rw [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      Matrix.kronecker_one_mulVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [hinit, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    rw [← eM.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem tb (mem_univ tb)]
    · have hhad : Gate.hadamardMatrix c false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        cases c <;> simp [Gate.hadamardMatrix]
      trans ∑ vm' : VReg × MReg, if ok = false ∧ mb = c ∧ mv = V.v0 then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (((if c then V.step ⟨(m / 2) / 2, by omega⟩ else 1 :
                unitaryGroup (VReg × MReg) ℂ) : Matrix _ _ ℂ) (v, mm) vm' *
              Q.initState.ofLp (mkHM tb vm'.1 vm'.2, p))
        else 0
      · refine sum_congr rfl fun vm' _ => ?_
        rw [show (((halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ : Matrix _ _ ℂ)
            (mkHV c ok tb v, mkHM mb mv mm) (mkHV false false false V.v0, eM (tb, vm'))) = _ from
          halveVerifier_step_zero_apply V hm c ok tb v mb mv mm false false false V.v0 tb vm'.1
            vm'.2, hhad, show eM (tb, vm') = mkHM tb vm'.1 vm'.2 from rfl]
        simp only [Bool.false_xor, true_and]
        split_ifs <;> ring
      · split_ifs <;> simp [Finset.mul_sum]
    · exact fun mb' _ hmb' => sum_eq_zero fun vm' _ => by
        rw [show (((halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ : Matrix _ _ ℂ)
            (mkHV c ok tb v, mkHM mb mv mm) (mkHV false false false V.v0, eM (mb', vm'))) = _ from
          halveVerifier_step_zero_apply V hm c ok tb v mb mv mm false false false V.v0 mb'
            vm'.1 vm'.2]
        simp [Ne.symm hmb']
  refine ⟨?_, ?_⟩
  · ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    rw [hslice false]
    simp only [Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, prodState_apply, ket_apply, halveBackState, halveMidVec, reindexVec_apply,
      halveMidEquiv, mkHM]
    by_cases hok : ok = false <;> by_cases hmb : mb = false <;> by_cases hmv : mv = V.v0 <;>
      simp [hok, hmb, hmv]
  · ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    rw [hslice true]
    simp only [↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, ket_apply,
      halveFwdState]
    rw [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      Matrix.kronecker_one_mulVec_apply, Matrix.mulVec, dotProduct]
    simp only [flipMsgB, unitaryEquiv_unitaryRight_one_permUnitary_apply, halveMidVec,
      reindexVec_apply, halveMidEquiv, flipMsgBPBigEquiv, Function.Involutive.toPerm,
      Equiv.coe_fn_symm_mk, prodState_apply, ket_apply, mkHM]
    by_cases hok : ok = false <;> by_cases hmb : mb = true <;> by_cases hmv : mv = V.v0 <;>
      simp [hok, hmb, hmv]

private theorem measureProb_xorOk_prodState {Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : Z → Prop) [DecidablePred P] (w : EuclideanSpace ℂ Z) :
    measureProb
        (unitaryEquiv (permUnitary (xorOkEquiv P)) (prodState (ket false) w))
        (univ.filter fun y : Bool × Z => y.1 = true) =
      measureProb w (univ.filter P) := by
  unfold measureProb
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
  refine sum_congr rfl fun z _ => ?_
  simp only [unitaryEquiv_permUnitary_apply, xorOkEquiv, Function.Involutive.toPerm,
    Equiv.coe_fn_symm_mk, prodState_apply, ket_apply]
  by_cases hP : P z <;> simp [hP]

private theorem halveCoinSlice_false_lt_mid {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k < (m / 2) / 2) (hk' : k ≤ halveMessages m / 2),
      halveCoinSlice (Q.stateAfter k hk') false =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          prodState (ket false) (halveBackState Q k (Nat.le_of_lt hk))
  | 0, _, _ => (halveCoinSlice_step0 Q).1
  | k + 1, hk, hk' => by
      rw [UnitaryProver.stateAfter, halveCoinSlice_step_succ V hm _ (Nat.succ_ne_zero k) false]
      rw [permUnitary_xorOkEquiv_of_false _ (fun _ => by simp [Nat.ne_of_lt hk]), one_mul]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_of_lt hk, ↓reduceDIte,
        halveCoinSlice_unitaryRight,
        halveCoinSlice_false_lt_mid Q k (Nat.lt_of_succ_lt hk) (Nat.le_of_succ_le hk'),
        map_smul, unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one]
      rfl

private theorem measureProb_halveCoinSlice_false_ge_mid {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (t : ℕ), (m / 2) / 2 ≤ t → ∀ (ht_le : t ≤ halveMessages m / 2),
      measureProb (halveCoinSlice (Q.stateAfter t ht_le) false)
          (univ.filter fun y => y.1 = true) =
        measureProb (halveBackState Q ((m / 2) / 2) le_rfl)
          (univ.filter (initSupportPred (PReg := HalvePBig VReg PReg) V)) / 2 := by
  intro t ht_ge ht_le
  induction t with
  | zero => omega
  | succ k ih =>
      by_cases hkm : k + 1 = (m / 2) / 2
      · rw [UnitaryProver.stateAfter, halveCoinSlice_step_succ V hm _ (Nat.succ_ne_zero k) false]
        simp only [Bool.false_eq_true, ↓reduceIte, hkm, le_rfl, ↓reduceDIte, true_and,
          halveCoinSlice_unitaryRight,
          halveCoinSlice_false_lt_mid Q k (by omega) (Nat.le_of_succ_le ht_le), unitaryEquiv_mul,
          map_smul, unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one, measureProb_smul,
          measureProb_xorOk_prodState, norm_inv_sqrt_sq zero_le_two, inv_mul_eq_div]
        have hback : halveBackState Q ((m / 2) / 2) le_rfl =
            halveBackState Q (k + 1) (le_of_eq hkm) := by
          congr 1
          exact hkm.symm
        rw [hback, halveBackState]
        simp [hkm]
      · rw [UnitaryProver.stateAfter, halveCoinSlice_step_succ V hm _ (Nat.succ_ne_zero k) false]
        rw [permUnitary_xorOkEquiv_of_false _ (fun _ => by simp [hkm]), one_mul]
        have hnle : ¬ (k + 1 ≤ (m / 2) / 2) := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hnle, ↓reduceDIte, unitaryLeft_one,
          kronUnitary_one, unitaryEquiv_one, halveCoinSlice_unitaryRight]
        have hpres := measureProb_kronUnitary_one_left
          (unitaryRight (ι := VReg) (liftTurnQ (Q.turn ⟨k, ht_le⟩)))
          (halveCoinSlice (Q.stateAfter k (Nat.le_of_succ_le ht_le)) false) {true}
        simp only [mem_singleton] at hpres
        rw [hpres, ih (by omega) (Nat.le_of_succ_le ht_le)]

private theorem halveCoinSlice_true_lt_r' {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k < halveMessages m / 2),
      halveCoinSlice (Q.stateAfter k (Nat.le_of_lt hk)) true =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          prodState (ket false) (halveFwdState Q k (Nat.le_of_lt hk))
  | 0, _ => (halveCoinSlice_step0 Q).2
  | k + 1, hk => by
      rw [UnitaryProver.stateAfter, halveCoinSlice_step_succ V hm _ (Nat.succ_ne_zero k) true]
      rw [permUnitary_xorOkEquiv_of_false _ (fun _ => by simp [Nat.ne_of_lt hk]), one_mul]
      simp only [↓reduceIte, halveCoinSlice_unitaryRight,
        halveCoinSlice_true_lt_r' Q k (Nat.lt_of_succ_lt hk), map_smul,
        unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one]
      rfl

private theorem halveVerifier_acceptProb_eq {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    Q.acceptProb =
      (measureProb (halveBackState Q ((m / 2) / 2) le_rfl)
          (univ.filter (initSupportPred (PReg := HalvePBig VReg PReg) V)) +
        acceptProbVec V.acc (halveFwdState Q (halveMessages m / 2) le_rfl)) / 2 := by
  set k := halveMessages m / 2 - 1
  have hk_succ : k + 1 = halveMessages m / 2 := Nat.sub_add_cancel (by grind)
  have htrue :
      measureProb (halveCoinSlice Q.finalState true) (univ.filter fun y => y.1 = true) =
        acceptProbVec V.acc (halveFwdState Q (halveMessages m / 2) le_rfl) / 2 := by
    have hfin : Q.finalState = Q.stateAfter (k + 1) (le_of_eq hk_succ) := by
      unfold UnitaryProver.finalState
      congr 1
      exact hk_succ.symm
    rw [hfin, UnitaryProver.stateAfter, halveCoinSlice_step_succ V hm _ (Nat.succ_ne_zero k) true]
    simp only [↓reduceIte, hk_succ, true_and, halveCoinSlice_unitaryRight,
      halveCoinSlice_true_lt_r' Q k (by omega), unitaryEquiv_mul, map_smul,
      unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one, measureProb_smul,
      measureProb_xorOk_prodState, norm_inv_sqrt_sq zero_le_two, inv_mul_eq_div]
    have hfwd : halveFwdState Q (halveMessages m / 2) le_rfl =
        halveFwdState Q (k + 1) (le_of_eq hk_succ) := by
      congr 1
      exact hk_succ.symm
    rw [hfwd, halveFwdState]
    simp only [hk_succ]
    rfl
  unfold UnitaryProver.acceptProb
  rw [acceptProbVec_halve_eq_sum_slices,
    show Q.finalState = Q.stateAfter (halveMessages m / 2) le_rfl from rfl,
    measureProb_halveCoinSlice_false_ge_mid Q (halveMessages m / 2) (by grind) le_rfl,
    ← show Q.finalState = Q.stateAfter (halveMessages m / 2) le_rfl from rfl, htrue]
  ring

/-! ### Completeness of `halveVerifier` -/

private def halveMPToBool (VReg MReg PReg : Type*) :
    HalveMReg VReg MReg × PReg ≃ Bool × (VReg × (MReg × PReg)) :=
  ⟨fun ((mb, mv, mm), p) => (mb, (mv, (mm, p))),
   fun (mb, (mv, (mm, p))) => ((mb, mv, mm), p), fun _ => rfl, fun _ => rfl⟩

private def honestInitEquiv (VReg MReg PReg : Type*) :
    Bool × ((VReg × MReg) × PReg) ≃ HalveMReg VReg MReg × PReg :=
  ⟨fun (mb, ((v, mm), p)) => ((mb, v, mm), p),
   fun ((mb, v, mm), p) => (mb, ((v, mm), p)), fun _ => rfl, fun _ => rfl⟩

private def embedHonestEquiv (VReg MReg PReg : Type*) :
    (Bool × Bool × VReg) × ((VReg × MReg) × PReg) ≃
      (VReg × MReg) × HalvePBig VReg PReg :=
  ⟨fun ((tb, mb, mv), (vm, p)) => (vm, (tb, mb, mv, p)),
   fun (vm, (tb, mb, mv, p)) => ((tb, mb, mv), (vm, p)), fun _ => rfl, fun _ => rfl⟩

private noncomputable def stateBefore {V : QIPVerifier m VReg MReg} (P : UnitaryProver V PReg) :
    (j : ℕ) → j ≤ m / 2 → EuclideanSpace ℂ ((VReg × MReg) × PReg)
  | 0, _ => P.initVec
  | j + 1, hj =>
      unitaryEquiv (unitaryRight (P.turn ⟨j, hj⟩)) (P.stateAfter j (Nat.le_of_succ_le hj))

private theorem stateAfter_eq_step_stateBefore {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) :
    ∀ (j : ℕ) (hj : j ≤ m / 2),
      P.stateAfter j hj =
        unitaryEquiv (unitaryLeft (V.step ⟨j, Nat.lt_succ_of_le hj⟩)) (stateBefore P j hj)
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem norm_stateBefore {V : QIPVerifier m VReg MReg} (P : UnitaryProver V PReg) :
    ∀ (j : ℕ) (hj : j ≤ m / 2), ‖stateBefore P j hj‖ = 1
  | 0, _ => P.norm_initVec
  | j + 1, _ => by
      simp only [stateBefore, LinearIsometryEquiv.norm_map, UnitaryProver.norm_stateAfter]

private noncomputable def honestHalveProver {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) : UnitaryProver (halveVerifier V hm) PReg where
  p0 := P.p0
  initState :=
    reindexVec (honestInitEquiv VReg MReg PReg)
      (prodState (ket false) (stateBefore P ((m / 2) / 2) (by omega)))
  norm_initState := by
    rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, one_mul, norm_stateBefore]
  turn k :=
    let mid := (m / 2) / 2
    let uFalse : unitaryGroup (MReg × PReg) ℂ :=
      if hk : k.val < mid then star (P.turn ⟨mid - 1 - k.val, by omega⟩) else 1
    let uTrue : unitaryGroup (MReg × PReg) ℂ :=
      P.turn ⟨mid + k.val, by grind⟩
    reindexUnitary (halveMPToBool VReg MReg PReg).symm
      (boolCtrlUnitary (kronUnitary 1 uFalse) (kronUnitary 1 uTrue))

private noncomputable def embedHonest (V : QIPVerifier m VReg MReg) (mb : Bool)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg) :=
  reindexVec (embedHonestEquiv VReg MReg PReg) (prodState (ket (false, mb, V.v0)) w)

private theorem embedHonest_unitaryLeft (V : QIPVerifier m VReg MReg) (mb : Bool)
    (U : unitaryGroup (VReg × MReg) ℂ) (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := HalvePBig VReg PReg) U) (embedHonest V mb w) =
      embedHonest V mb (unitaryEquiv (unitaryLeft (τ := PReg) U) w) :=
  unitaryEquiv_reindexVec_prodState_ket (embedHonestEquiv VReg MReg PReg) (false, mb, V.v0) _ _
    (fun ⟨tb', b', mv'⟩ ⟨⟨v', m'⟩, p'⟩ ⟨⟨v, mm⟩, p⟩ => by
      simp only [embedHonestEquiv, Equiv.coe_fn_mk, unitaryLeft_apply]
      change (if (((tb', b', mv', p') : Bool × Bool × VReg × PReg) = (false, mb, V.v0, p)) then
          (U : Matrix _ _ ℂ) (v', m') (v, mm) else 0) = _
      simp only [Prod.mk.injEq]
      by_cases h1 : tb' = false <;> by_cases h2 : b' = mb <;> by_cases h3 : mv' = V.v0 <;>
        by_cases h4 : p' = p <;> simp [h1, h2, h3, h4]) w

private theorem embedHonest_flipMsgB (V : QIPVerifier m VReg MReg)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryRight (ι := VReg) (flipMsgB (VReg := VReg) (MReg := MReg) (PReg := PReg)))
        (embedHonest V false w) =
      embedHonest V true w := by
  ext ⟨vm, ⟨tb, b, mv, p⟩⟩
  rw [flipMsgB, unitaryEquiv_unitaryRight_one_permUnitary_apply]
  simp only [embedHonest, reindexVec_apply, embedHonestEquiv, flipMsgBPBigEquiv,
    Function.Involutive.toPerm, Equiv.coe_fn_symm_mk, prodState_apply, ket_apply]
  cases b <;> simp

private theorem embedHonest_liftTurn_boolCtrl (V : QIPVerifier m VReg MReg) (mb : Bool)
    (U0 U1 : unitaryGroup (MReg × PReg) ℂ) (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv
        (unitaryRight (ι := VReg)
          (liftTurnQ
            (reindexUnitary (halveMPToBool VReg MReg PReg).symm
              (boolCtrlUnitary (kronUnitary 1 U0) (kronUnitary 1 U1)))))
        (embedHonest V mb w) =
      embedHonest V mb (unitaryEquiv (unitaryRight (ι := VReg) (if mb then U1 else U0)) w) :=
  unitaryEquiv_reindexVec_prodState_ket (embedHonestEquiv VReg MReg PReg) (false, mb, V.v0) _ _
    (fun ⟨tb', b', mv'⟩ ⟨⟨v', m'⟩, p'⟩ ⟨⟨v, mm⟩, p⟩ => by
      simp only [embedHonestEquiv, Equiv.coe_fn_mk, unitaryRight_apply, liftTurnQ,
        reindexUnitary_coe, submatrix_apply, Equiv.symm_symm, kronUnitary_coe,
        OneMemClass.coe_one, kroneckerMap_apply, Matrix.one_apply]
      let hm1 : HalveMReg VReg MReg := (b', mv', m')
      let hm2 : HalveMReg VReg MReg := (mb, V.v0, mm)
      have h1 : (halveMPToTrash VReg MReg PReg) (m', (tb', b', mv', p')) =
          (tb', (hm1, p')) := rfl
      have h2 : (halveMPToTrash VReg MReg PReg) (mm, (false, mb, V.v0, p)) =
          (false, (hm2, p)) := rfl
      have h3 : (halveMPToBool VReg MReg PReg) (hm1, p') = (b', (mv', (m', p'))) := rfl
      have h4 : (halveMPToBool VReg MReg PReg) (hm2, p) = (mb, (V.v0, (mm, p))) := rfl
      simp only [h1, h2]
      simp only [h3, h4, boolCtrlUnitary_apply]
      cases mb <;> cases b' <;> by_cases hv : v' = v <;> by_cases htb : tb' = false <;>
        by_cases hmv : mv' = V.v0 <;> simp [hv, htb, hmv]) w

private theorem honestHalveProver_midVec {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    halveMidVec (honestHalveProver hm P) =
      embedHonest V false (stateBefore P ((m / 2) / 2) (by omega)) := by
  ext ⟨⟨v, mm⟩, ⟨tb, b, mv, p⟩⟩
  simp only [halveMidVec, honestHalveProver, embedHonest, reindexVec_apply, prodState_apply,
    ket_apply]
  change (if (b, mv) = (false, V.v0) then 1 else 0) *
      ((if tb = false then 1 else 0) * (stateBefore P ((m / 2) / 2) (by omega)).ofLp ((v, mm), p)) =
    (if (tb, b, mv) = (false, false, V.v0) then 1 else 0) *
      (stateBefore P ((m / 2) / 2) (by omega)).ofLp ((v, mm), p)
  by_cases htb : tb = false <;> by_cases hb : b = false <;> by_cases hmv : mv = V.v0 <;>
    simp [htb, hb, hmv]

private theorem honestHalveProver_back {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    ∀ (k : ℕ) (hk : k ≤ (m / 2) / 2),
      halveBackState (honestHalveProver hm P) k hk =
        embedHonest V false (stateBefore P ((m / 2) / 2 - k) (by omega))
  | 0, _ => honestHalveProver_midVec hm P
  | k + 1, hk => by
      have hk_lt : k < (m / 2) / 2 := Nat.lt_of_succ_le hk
      dsimp only [halveBackState]
      rw [honestHalveProver_back hm P k hk_lt.le]
      dsimp only [honestHalveProver]
      rw [embedHonest_liftTurn_boolCtrl]
      simp only [Bool.false_eq_true, ↓reduceIte, hk_lt, ↓reduceDIte, embedHonest_unitaryLeft]
      congr 1
      have hsb : stateBefore P ((m / 2) / 2 - k) (by omega) =
          stateBefore P (((m / 2) / 2 - (k + 1)) + 1) (by omega) := by
        congr 1
        omega
      rw [hsb, stateBefore,
        show (⟨(m / 2) / 2 - 1 - k, by omega⟩ : Fin (m / 2)) =
          ⟨(m / 2) / 2 - (k + 1), by omega⟩ from Fin.ext (by grind),
        ← unitaryRight_star, unitaryEquiv_star_cancel, stateAfter_eq_step_stateBefore,
        ← unitaryLeft_star, unitaryEquiv_star_cancel]

private theorem honestHalveProver_fwd {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    ∀ (k : ℕ) (hk : k ≤ halveMessages m / 2),
      halveFwdState (honestHalveProver hm P) k hk =
        embedHonest V true (P.stateAfter ((m / 2) / 2 + k) (by grind))
  | 0, _ => by
      dsimp only [halveFwdState]
      rw [honestHalveProver_midVec, embedHonest_flipMsgB, embedHonest_unitaryLeft]
      congr 1
      exact (stateAfter_eq_step_stateBefore P ((m / 2) / 2) (by omega)).symm
  | k + 1, hk => by
      dsimp only [halveFwdState]
      rw [honestHalveProver_fwd hm P k (Nat.le_of_succ_le hk)]
      dsimp only [honestHalveProver]
      rw [embedHonest_liftTurn_boolCtrl]
      simp only [↓reduceIte, embedHonest_unitaryLeft]
      congr 1

/-- Completeness of one single-instance finite-dimensional round-halving step toward #12378: if
`P` achieves acceptance probability at least `c` against `V`, then there exists a unitary prover on
the same private register `PReg` achieving at least `(1 + c) / 2` against `halveVerifier V hm`. -/
theorem halveVerifier_completeness (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) {c : ℝ} (hc : c ≤ P.acceptProb) :
    ∃ Q : UnitaryProver (halveVerifier V hm) PReg, (1 + c) / 2 ≤ Q.acceptProb := by
  refine ⟨honestHalveProver hm P, ?_⟩
  rw [halveVerifier_acceptProb_eq, honestHalveProver_back, honestHalveProver_fwd]
  have hsb : stateBefore P ((m / 2) / 2 - (m / 2) / 2) (by omega) = P.initVec := by
    have : (m / 2) / 2 - (m / 2) / 2 = 0 := Nat.sub_self _
    exact Eq.trans (by congr 1) (rfl : stateBefore P 0 (Nat.zero_le _) = P.initVec)
  have h1 :
      measureProb (embedHonest V false (stateBefore P ((m / 2) / 2 - (m / 2) / 2) (by omega)))
          (univ.filter (initSupportPred (PReg := HalvePBig VReg PReg) V)) = 1 := by
    rw [hsb, embedHonest, measureProb_reindexVec, measureProb_prodState_ket]
    exact measureProb_initVec_eq_one P
  have h2 :
      acceptProbVec V.acc
          (embedHonest V true (P.stateAfter ((m / 2) / 2 + halveMessages m / 2) (by grind))) =
        P.acceptProb := by
    unfold acceptProbVec UnitaryProver.acceptProb UnitaryProver.finalState
    rw [embedHonest, measureProb_reindexVec, measureProb_prodState_ket]
    congr 2
    grind
  rw [h1, h2]
  linarith

/-! ### Soundness of `halveVerifier` -/

private noncomputable def simHalveTurns {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (Q : UnitaryProver (halveVerifier V hm) PReg)
    (t : Fin (m / 2)) : unitaryGroup (MReg × HalvePBig VReg PReg) ℂ :=
  let mid := (m / 2) / 2
  if hlt : t.val + 1 < mid then
    star (liftTurnQ (Q.turn ⟨mid - 1 - t.val, by grind⟩))
  else if heq : t.val + 1 = mid then
    flipMsgB * star (liftTurnQ (Q.turn ⟨0, by grind⟩))
  else
    liftTurnQ (Q.turn ⟨t.val - mid, by grind⟩)

private theorem protocolUnitary_simHalve_lt_mid {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (t : ℕ) (ht : t < (m / 2) / 2),
      unitaryEquiv (protocolUnitary V (simHalveTurns hm Q) t (by omega))
          (halveBackState Q ((m / 2) / 2) le_rfl) =
        unitaryEquiv
          (unitaryRight (ι := VReg) (liftTurnQ (Q.turn ⟨(m / 2) / 2 - 1 - t, by grind⟩)))
          (halveBackState Q ((m / 2) / 2 - 1 - t) (by omega))
  | 0, _ => by
      have hback : halveBackState Q ((m / 2) / 2) le_rfl =
          halveBackState Q (((m / 2) / 2 - 1) + 1) (by omega) := by
        congr 1
        omega
      rw [protocolUnitary, hback, halveBackState,
        show (⟨(m / 2) / 2 - (((m / 2) / 2 - 1) + 1), by omega⟩ : Fin (m / 2 + 1)) =
          ⟨0, Nat.succ_pos _⟩ from Fin.ext (by grind),
        ← unitaryLeft_star, unitaryEquiv_cancel_star]
      congr 3
  | t + 1, ht => by
      rw [protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
        protocolUnitary_simHalve_lt_mid hm Q t (Nat.lt_of_succ_lt ht)]
      have hturn : simHalveTurns hm Q ⟨t, by omega⟩ =
          star (liftTurnQ (Q.turn ⟨(m / 2) / 2 - 1 - t, by grind⟩)) := by
        simp only [simHalveTurns, ht, ↓reduceDIte]
      have hback : halveBackState Q ((m / 2) / 2 - 1 - t) (by omega) =
          halveBackState Q (((m / 2) / 2 - 1 - (t + 1)) + 1) (by omega) := by
        congr 1
        omega
      rw [hturn, ← unitaryRight_star, unitaryEquiv_star_cancel, hback, halveBackState,
        show (⟨(m / 2) / 2 - (((m / 2) / 2 - 1 - (t + 1)) + 1), by omega⟩ : Fin (m / 2 + 1)) =
          ⟨t + 1, by omega⟩ from Fin.ext (by grind),
        ← unitaryLeft_star, unitaryEquiv_cancel_star]

private theorem protocolUnitary_simHalve_ge_mid {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k ≤ halveMessages m / 2),
      unitaryEquiv
          (protocolUnitary V (simHalveTurns hm Q) ((m / 2) / 2 + k) (by grind))
          (halveBackState Q ((m / 2) / 2) le_rfl) =
        halveFwdState Q k hk
  | 0, _ => by
      set t := (m / 2) / 2 - 1
      have ht_succ : t + 1 = (m / 2) / 2 := Nat.sub_add_cancel (by omega)
      have hprot : protocolUnitary V (simHalveTurns hm Q) ((m / 2) / 2 + 0) (by omega) =
          protocolUnitary V (simHalveTurns hm Q) (t + 1) (by omega) := by
        congr 1
        omega
      rw [hprot, protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
        protocolUnitary_simHalve_lt_mid hm Q t (by omega)]
      have hturn : simHalveTurns hm Q ⟨t, by omega⟩ =
          flipMsgB * star (liftTurnQ (Q.turn ⟨0, by grind⟩)) := by
        simp only [simHalveTurns, ht_succ, lt_irrefl, ↓reduceDIte]
      have hback0 : halveBackState Q ((m / 2) / 2 - 1 - t) (by omega) = halveMidVec Q := by
        have h : halveBackState Q ((m / 2) / 2 - 1 - t) (by omega) =
            halveBackState Q 0 (Nat.zero_le _) := by
          congr 1
          omega
        rw [h, halveBackState]
      rw [hturn,
        show (⟨(m / 2) / 2 - 1 - t, by grind⟩ : Fin (halveMessages m / 2)) =
          ⟨0, by grind⟩ from Fin.ext (by grind),
        hback0, unitaryRight_mul, unitaryEquiv_mul, ← unitaryRight_star, unitaryEquiv_star_cancel,
        show (⟨t + 1, by omega⟩ : Fin (m / 2 + 1)) = ⟨(m / 2) / 2, by omega⟩ from Fin.ext ht_succ,
        halveFwdState]
  | k + 1, hk => by
      change unitaryEquiv (protocolUnitary V (simHalveTurns hm Q) (((m / 2) / 2 + k) + 1) _) _ = _
      rw [protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
        protocolUnitary_simHalve_ge_mid hm Q k (Nat.le_of_succ_le hk)]
      have hturn : simHalveTurns hm Q ⟨(m / 2) / 2 + k, by grind⟩ = liftTurnQ (Q.turn ⟨k, hk⟩) := by
        simp only [simHalveTurns, show ¬ ((m / 2) / 2 + k + 1 < (m / 2) / 2) by omega,
          show ¬ ((m / 2) / 2 + k + 1 = (m / 2) / 2) by omega, ↓reduceDIte]
        congr 3
        omega
      rw [hturn, halveFwdState]
      rfl

/-- Soundness of one single-instance finite-dimensional round-halving step toward #12378: if
`qipUnitaryValue V ≤ s`, then `qipUnitaryValue (halveVerifier V hm) ≤ (1 + √s) / 2`. -/
theorem halveVerifier_soundness (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    {s : ℝ} (hV : qipUnitaryValue V ≤ s) :
    qipUnitaryValue (halveVerifier V hm) ≤ (1 + Real.sqrt s) / 2 := by
  rw [qipUnitaryValue_le_iff]
  intro d Q
  have : Nonempty (HalvePBig VReg (Fin (d + 1))) := ⟨(false, false, V.v0, Q.p0)⟩
  set ψ_back := halveBackState Q ((m / 2) / 2) le_rfl
  set ψ_fwd := halveFwdState Q (halveMessages m / 2) le_rfl
  set S_init := univ.filter (initSupportPred (PReg := HalvePBig VReg (Fin (d + 1))) V)
  set p_false := measureProb ψ_back S_init
  rw [halveVerifier_acceptProb_eq]
  by_cases hp0 : p_false = 0
  · have hfwd_le := acceptProbVec_le_one V.acc (norm_halveFwdState Q (halveMessages m / 2) le_rfl)
    have hsqrt_nonneg := Real.sqrt_nonneg s
    change (p_false + acceptProbVec V.acc ψ_fwd) / 2 ≤ (1 + Real.sqrt s) / 2
    linarith
  · obtain ⟨ψ_valid, hnorm_valid, hsupp_valid, hinner_sq⟩ := exists_normalized_projection ψ_back
      S_init (lt_of_le_of_ne (measureProb_nonneg ψ_back S_init) (Ne.symm hp0))
    let U_full := protocolUnitary V (simHalveTurns hm Q) (m / 2) le_rfl
    have hU_back : unitaryEquiv U_full ψ_back = ψ_fwd := by
      have heq : (m / 2) / 2 + halveMessages m / 2 = m / 2 := by grind
      have hU : U_full = protocolUnitary V (simHalveTurns hm Q)
          ((m / 2) / 2 + halveMessages m / 2) (le_of_eq heq) := by
        unfold U_full
        congr 1
        exact heq.symm
      exact hU ▸ protocolUnitary_simHalve_ge_mid hm Q (halveMessages m / 2) le_rfl
    set y := unitaryEquiv U_full ψ_valid
    have hy_norm : ‖y‖ = 1 := by simp only [y, LinearIsometryEquiv.norm_map, hnorm_valid]
    have hinner_yx : ‖⟪y, ψ_fwd⟫_ℂ‖ ^ 2 = p_false := by
      rw [← hU_back]
      simpa only [y, LinearIsometryEquiv.inner_map_map] using hinner_sq
    have hy_prob : acceptProbVec V.acc y ≤ s := by
      obtain ⟨P_sim, hP_sim⟩ := exists_prover_finalState_eq_protocolUnitary (V := V) (by omega)
        (simHalveTurns hm Q) hnorm_valid fun z hz =>
          hsupp_valid z (fun hmem => hz (mem_filter.mp hmem).2)
      change P_sim.finalState = y at hP_sim
      rw [← hP_sim]
      exact (acceptProb_le_qipUnitaryValue V P_sim).trans hV
    have hbound := half_add_measureProb_le_one_add_sqrt_div_two
      (norm_halveFwdState Q (halveMessages m / 2) le_rfl) hy_norm
      (univ.filter fun z : (VReg × MReg) × HalvePBig VReg (Fin (d + 1)) => z.1.1 ∈ V.acc) hy_prob
    rw [hinner_yx] at hbound
    exact hbound

end HalvingVerifier

end Cslib.Quantum
