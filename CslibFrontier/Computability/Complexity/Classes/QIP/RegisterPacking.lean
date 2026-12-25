/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Ring

/-!
# Low-Bit Register Packings for `QIP` Verifier Transformations

Round halving (`Cslib.Quantum.halveVerifier`) and perfect completeness
(`Cslib.Quantum.toPerfectCompleteness`) both add `Bool` flags to a verifier's private register and
use a message register of the form `Bool × VReg × MReg`. This module gives the `Fin` indexings used
by polynomial-space entry-oracle lifts for these transformations (such as round compression in
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.CompressOracle`), with every
flag in a low-order bit.

## Main definitions

* `Cslib.Quantum.packLowBit`: `(b, a)` is packed as `b.toNat + 2 * e a`.
* `Cslib.Quantum.packTwoLowBits`: `(b, c, a)` is packed as `b.toNat + 2 * c.toNat + 4 * e a`.
* `Cslib.Quantum.packLowBitProd`: `(b, v, m)` is packed as `b.toNat + 2 * (eV v + dV * eM m)`.

## Main results

* `Cslib.Quantum.packLowBit_apply_val`, `Cslib.Quantum.packTwoLowBits_apply_val`,
  `Cslib.Quantum.packLowBitProd_apply_val`: numeric values of the packings.
* `Cslib.Quantum.packLowBit_symm_apply`, `Cslib.Quantum.packTwoLowBits_symm_apply`,
  `Cslib.Quantum.packLowBitProd_symm_apply`: inverses by division and remainder.
-/

public section

namespace Cslib.Quantum

variable {α VReg MReg : Type*} {d dV dM : ℕ}

/-- Pack a flag bit and an indexed register into `Fin (2 * d)`, with the flag in the lowest bit. -/
def packLowBit (e : α ≃ Fin d) : Bool × α ≃ Fin (2 * d) :=
  ((Equiv.prodComm Bool α).trans (e.prodCongr finTwoEquiv.symm)).trans
    (finProdFinEquiv.trans (finCongr (mul_comm d 2)))

/-- Numeric value of `packLowBit`. -/
@[simp] theorem packLowBit_apply_val (e : α ≃ Fin d) (b : Bool) (a : α) :
    (packLowBit e (b, a)).val = b.toNat + 2 * (e a).val := by
  have hb : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  simp only [packLowBit, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.prodCongr_apply, Prod.map_apply, finCongr_apply_coe, finProdFinEquiv_apply_val, hb]

/-- Inverse formula for `packLowBit`. -/
@[simp] theorem packLowBit_symm_apply (e : α ≃ Fin d) (x : Fin (2 * d)) :
    (packLowBit e).symm x =
      (decide (x.val % 2 = 1), e.symm ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩) := by
  have hbit : ∀ i : Fin 2, finTwoEquiv i = decide (i.val = 1) := by decide
  simp only [packLowBit, Equiv.symm_trans_apply, finCongr_symm, finProdFinEquiv_symm_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.map_apply, Prod.swap_prod_mk, hbit]
  rfl

/-- Pack two flag bits and an indexed register into `Fin (4 * d)`, with the flags in the two lowest
bits. -/
def packTwoLowBits (e : α ≃ Fin d) : Bool × Bool × α ≃ Fin (4 * d) :=
  (packLowBit (packLowBit e)).trans (finCongr (by ring))

/-- Numeric value of `packTwoLowBits`. -/
@[simp] theorem packTwoLowBits_apply_val (e : α ≃ Fin d) (b c : Bool) (a : α) :
    (packTwoLowBits e (b, c, a)).val = b.toNat + 2 * c.toNat + 4 * (e a).val := by
  simp only [packTwoLowBits, Equiv.trans_apply, finCongr_apply_coe, packLowBit_apply_val]
  ring

/-- Inverse formula for `packTwoLowBits`. -/
@[simp] theorem packTwoLowBits_symm_apply (e : α ≃ Fin d) (x : Fin (4 * d)) :
    (packTwoLowBits e).symm x =
      (decide (x.val % 2 = 1), decide (x.val / 2 % 2 = 1),
        e.symm ⟨x.val / 4, Nat.div_lt_of_lt_mul x.isLt⟩) := by
  simp only [packTwoLowBits, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
    packLowBit_symm_apply, Fin.val_cast, Nat.div_div_eq_div_mul]

/-- Pack a flag bit and two indexed registers into `Fin (2 * (dV * dM))`, with the flag in the
lowest bit and the first register in the lower-order digit. -/
def packLowBitProd (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM) :
    Bool × VReg × MReg ≃ Fin (2 * (dV * dM)) :=
  packLowBit (((Equiv.prodComm VReg MReg).trans (eM.prodCongr eV)).trans
    (finProdFinEquiv.trans (finCongr (mul_comm dM dV))))

/-- Numeric value of `packLowBitProd`. -/
@[simp] theorem packLowBitProd_apply_val (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (b : Bool) (v : VReg) (m : MReg) :
    (packLowBitProd eV eM (b, v, m)).val = b.toNat + 2 * ((eV v).val + dV * (eM m).val) := by
  rw [packLowBitProd, packLowBit_apply_val]
  rfl

/-- Inverse formula for `packLowBitProd`. -/
@[simp] theorem packLowBitProd_symm_apply (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (x : Fin (2 * (dV * dM))) :
    (packLowBitProd eV eM).symm x =
      (decide (x.val % 2 = 1),
        eV.symm ⟨x.val / 2 % dV, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have hx := x.isLt
          simp [h] at hx)⟩,
        eM.symm ⟨x.val / 2 / dV,
          Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul x.isLt)⟩) := by
  rw [packLowBitProd, packLowBit_symm_apply]
  rfl

/-- The shared register packings place each flag in a low-order bit and the first register in the
lower-order digit, in both directions and at nonzero register indices. -/
private example :
    let eV := Equiv.refl (Fin 4)
    let eM := Equiv.refl (Fin 2)
    (packLowBit eV (true, 2)).val = 5 ∧
    (packLowBit eV).symm 4 = (false, 2) ∧
    (packTwoLowBits eV (true, false, 1)).val = 5 ∧
    (packTwoLowBits eV).symm 6 = (false, true, 1) ∧
    (packLowBitProd eV eM (false, 1, 1)).val = 10 ∧
    (packLowBitProd eV eM).symm 11 = (true, 1, 1) := by
  intro eV eM
  rw [packLowBit_apply_val, packLowBit_symm_apply, packTwoLowBits_apply_val,
    packTwoLowBits_symm_apply, packLowBitProd_apply_val, packLowBitProd_symm_apply]
  decide

end Cslib.Quantum
