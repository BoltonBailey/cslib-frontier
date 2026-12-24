/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Prod

/-!
# Register and Message-Count Definitions for QIP Parallelization

Defines the message count `Cslib.Quantum.halveMessages`, iterated halving depth
`Cslib.Quantum.halvingDepth` and their shared numeric bounds, single-step halving registers
`Cslib.Quantum.HalveVReg` and `Cslib.Quantum.HalveMReg`, and iterated `m`-to-`3` compression
registers `Cslib.Quantum.CompressedRegs`, `Cslib.Quantum.CompressedVReg`, and
`Cslib.Quantum.CompressedMReg` together with their `Fintype` and `DecidableEq` instances.

## Main definitions

* `Cslib.Quantum.halveMessages`: message count `2 * ((m / 2 + 1) / 2) + 1` after one halving step.
* `Cslib.Quantum.halvingDepth`: number of `halveMessages` steps needed to reduce `m` below `4`.
* `Cslib.Quantum.HalveVReg`, `Cslib.Quantum.HalveMReg`: verifier and message registers of the
  halved protocol.
* `Cslib.Quantum.CompressedRegs`, `Cslib.Quantum.compressedRegsInst`: fuel-bounded register-pair
  recursion and typeclass transport for iterated round halving.
* `Cslib.Quantum.CompressedVReg`, `Cslib.Quantum.CompressedMReg`: verifier and message registers
  of the `3`-message compressed protocol.

## Main results

* `Cslib.Quantum.two_pow_halvingDepth_le_two_mul_sub`, `Cslib.Quantum.two_pow_halvingDepth_le`:
  exponential upper bounds `2 ^ halvingDepth m ≤ 2 * (m / 2 - 1)` (for `4 ≤ m`) and
  `2 ^ halvingDepth m ≤ m` (for `1 ≤ m`).
-/

public section

namespace Cslib.Quantum

/-- Number of messages after one step of Kitaev–Watrous parallelization (`m ≥ 4`). -/
@[expose] def halveMessages (m : ℕ) : ℕ :=
  2 * ((m / 2 + 1) / 2) + 1

/-- Half of `halveMessages m` equals `(m / 2 + 1) / 2`. -/
theorem halveMessages_div_two (m : ℕ) : halveMessages m / 2 = (m / 2 + 1) / 2 := by
  unfold halveMessages
  omega

/-- `halveMessages` strictly decreases any message count `m ≥ 4`. -/
theorem halveMessages_lt {m : ℕ} (hm : 4 ≤ m) : halveMessages m < m := by
  unfold halveMessages
  omega

/-- `halveMessages m` stays at least `3` whenever `4 ≤ m`. -/
theorem three_le_halveMessages {m : ℕ} (hm : 4 ≤ m) : 3 ≤ halveMessages m := by
  unfold halveMessages
  omega

/-- Number of `halveMessages` steps needed to reduce `m` below `4`. -/
def halvingDepth (m : ℕ) : ℕ :=
  if h : 4 ≤ m then halvingDepth (halveMessages m) + 1 else 0
termination_by m
decreasing_by exact halveMessages_lt h

/-- `halvingDepth m = 0` for `m < 4`. -/
theorem halvingDepth_of_lt_four {m : ℕ} (hm : m < 4) : halvingDepth m = 0 := by
  rw [halvingDepth]
  simp [show ¬ 4 ≤ m by omega]

/-- One-step recursion equation for `halvingDepth` when `4 ≤ m`. -/
theorem halvingDepth_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    halvingDepth m = halvingDepth (halveMessages m) + 1 := by
  rw [halvingDepth]
  simp [hm]

/-- Sharp exponential bound `2 ^ halvingDepth m ≤ 2 * (m / 2 - 1)` for `4 ≤ m`. -/
theorem two_pow_halvingDepth_le_two_mul_sub :
    ∀ {m : ℕ}, 4 ≤ m → 2 ^ halvingDepth m ≤ 2 * (m / 2 - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rw [halvingDepth_of_four_le hm, Nat.pow_succ]
    by_cases h4 : 4 ≤ halveMessages m
    · have hih := ih (halveMessages m) (halveMessages_lt hm) h4
      have hdiv := halveMessages_div_two m
      omega
    · rw [halvingDepth_of_lt_four (by omega)]
      omega

/-- `2 ^ halvingDepth m ≤ m` for every `1 ≤ m`. -/
theorem two_pow_halvingDepth_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ halvingDepth m ≤ m := by
  by_cases h4 : 4 ≤ m
  · have := two_pow_halvingDepth_le_two_mul_sub h4
    omega
  · rw [halvingDepth_of_lt_four (by omega)]
    omega

/-- Verifier private register `(coin, ok, trash_b, v)` of the halved verifier. -/
@[expose] def HalveVReg (VReg : Type*) := Bool × Bool × Bool × VReg

/-- Message register `(msg_b, msg_v, msg_m)` of the halved verifier. -/
@[expose] def HalveMReg (VReg MReg : Type*) := Bool × VReg × MReg

/-- `Fintype` instance for `HalveVReg`. -/
instance instFintypeHalveVReg {VReg : Type*} [Fintype VReg] : Fintype (HalveVReg VReg) :=
  inferInstanceAs (Fintype (Bool × Bool × Bool × VReg))

/-- `DecidableEq` instance for `HalveVReg`. -/
instance instDecidableEqHalveVReg {VReg : Type*} [DecidableEq VReg] :
    DecidableEq (HalveVReg VReg) :=
  inferInstanceAs (DecidableEq (Bool × Bool × Bool × VReg))

/-- `Fintype` instance for `HalveMReg`. -/
instance instFintypeHalveMReg {VReg MReg : Type*} [Fintype VReg] [Fintype MReg] :
    Fintype (HalveMReg VReg MReg) :=
  inferInstanceAs (Fintype (Bool × VReg × MReg))

/-- `DecidableEq` instance for `HalveMReg`. -/
instance instDecidableEqHalveMReg {VReg MReg : Type*} [DecidableEq VReg] [DecidableEq MReg] :
    DecidableEq (HalveMReg VReg MReg) :=
  inferInstanceAs (DecidableEq (Bool × VReg × MReg))

section CompressedRegisters

universe u

/-- Fuel-bounded structural recursion computing the `(VReg, MReg)` register pair of the
`3`-message compressed protocol: for `fuel + 1`, pads `m = 2` to `(VReg × MReg, MReg)`, leaves
`m ∈ {0, 1, 3}` unchanged, and iterates `HalveVReg`/`HalveMReg` on `m + 4`; returns
`(VReg, MReg)` when `fuel = 0`. -/
@[expose] def CompressedRegs : ℕ → Type u → Type u → ℕ → Type u × Type u
  | 0, VReg, MReg, _ => (VReg, MReg)
  | _ + 1, VReg, MReg, 0 => (VReg, MReg)
  | _ + 1, VReg, MReg, 1 => (VReg, MReg)
  | _ + 1, VReg, MReg, 2 => (VReg × MReg, MReg)
  | _ + 1, VReg, MReg, 3 => (VReg, MReg)
  | fuel + 1, VReg, MReg, k + 4 =>
      CompressedRegs fuel (HalveVReg VReg) (HalveMReg VReg MReg) (halveMessages (k + 4))
termination_by structural fuel => fuel

/-- Transport any register typeclass preserved by products and single-step halving along
`CompressedRegs`. -/
@[expose] def compressedRegsInst (C : Type u → Type u)
    (hProd : ∀ (V M : Type u), C V → C M → C (V × M))
    (hHalveV : ∀ (V : Type u), C V → C (HalveVReg V))
    (hHalveM : ∀ (V M : Type u), C V → C M → C (HalveMReg V M)) :
    ∀ (fuel : ℕ) (VReg MReg : Type u), C VReg → C MReg → (m : ℕ) →
      C (CompressedRegs fuel VReg MReg m).1 × C (CompressedRegs fuel VReg MReg m).2
  | 0, _, _, hV, hM, _ => (hV, hM)
  | _ + 1, _, _, hV, hM, 0 => (hV, hM)
  | _ + 1, _, _, hV, hM, 1 => (hV, hM)
  | _ + 1, VReg, MReg, hV, hM, 2 => (hProd VReg MReg hV hM, hM)
  | _ + 1, _, _, hV, hM, 3 => (hV, hM)
  | fuel + 1, VReg, MReg, hV, hM, k + 4 =>
      compressedRegsInst C hProd hHalveV hHalveM fuel
        (HalveVReg VReg) (HalveMReg VReg MReg)
        (hHalveV VReg hV) (hHalveM VReg MReg hV hM) (halveMessages (k + 4))
termination_by structural fuel => fuel

/-- Verifier private register of the `3`-message verifier produced by `compressToThreeVerifier`. -/
@[expose] def CompressedVReg (VReg MReg : Type u) (m : ℕ) : Type u :=
  (CompressedRegs m VReg MReg m).1

/-- Message register of the `3`-message verifier produced by `compressToThreeVerifier`. -/
@[expose] def CompressedMReg (VReg MReg : Type u) (m : ℕ) : Type u :=
  (CompressedRegs m VReg MReg m).2

/-- `Fintype` instance for `CompressedVReg`. -/
instance instFintypeCompressedVReg {VReg MReg : Type u} [Fintype VReg] [Fintype MReg] {m : ℕ} :
    Fintype (CompressedVReg VReg MReg m) :=
  (compressedRegsInst Fintype @instFintypeProd @instFintypeHalveVReg @instFintypeHalveMReg
    m VReg MReg inferInstance inferInstance m).1

/-- `DecidableEq` instance for `CompressedVReg`. -/
instance instDecidableEqCompressedVReg {VReg MReg : Type u} [DecidableEq VReg] [DecidableEq MReg]
    {m : ℕ} : DecidableEq (CompressedVReg VReg MReg m) :=
  (compressedRegsInst DecidableEq @instDecidableEqProd @instDecidableEqHalveVReg
    @instDecidableEqHalveMReg m VReg MReg inferInstance inferInstance m).1

/-- `Fintype` instance for `CompressedMReg`. -/
instance instFintypeCompressedMReg {VReg MReg : Type u} [Fintype VReg] [Fintype MReg] {m : ℕ} :
    Fintype (CompressedMReg VReg MReg m) :=
  (compressedRegsInst Fintype @instFintypeProd @instFintypeHalveVReg @instFintypeHalveMReg
    m VReg MReg inferInstance inferInstance m).2

/-- `DecidableEq` instance for `CompressedMReg`. -/
instance instDecidableEqCompressedMReg {VReg MReg : Type u} [DecidableEq VReg] [DecidableEq MReg]
    {m : ℕ} : DecidableEq (CompressedMReg VReg MReg m) :=
  (compressedRegsInst DecidableEq @instDecidableEqProd @instDecidableEqHalveVReg
    @instDecidableEqHalveMReg m VReg MReg inferInstance inferInstance m).2

end CompressedRegisters

end Cslib.Quantum
