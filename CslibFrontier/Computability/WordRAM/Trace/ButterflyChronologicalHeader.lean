/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# Native chronological predecessor header

The verifier decodes the status and the PC or return value from two consecutive
fields of k cells. Each scan reads one as true and all other cells as false.
The header uses the decoded values and does not check the binary-cell verdict.

## Main results

* `exec` decodes both fields and preserves memory.
* `exec_row` identifies the two registers with the corresponding tick columns.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Header

open Clock

/-- Decode the two adjacent fields in separate register banks. -/
def code : Code .exact 16 :=
  PackedFieldScan.code.followedBy PackedFieldScan.code

/-- The address and width initialize both read banks. -/
@[expose] def initial (base k : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  (PackedFieldScan.initial base k mem).banks (PackedFieldScan.initial (base + k) k mem).regs

/-- Decoded predecessor status. -/
abbrev status : Fin 16 := Fin.castAdd 8 PackedFieldScan.value

/-- Decoded predecessor PC or return value. -/
abbrev value : Fin 16 := Fin.natAdd 8 PackedFieldScan.value

/-- Both native readers preserve the entire memory, including cells outside the two fields. -/
theorem exec {m k : ℕ} (base : ℕ) (mem : ℕ → ℕ)
    (room : Fits m (base + k + k)) (width : k ≤ m) :
    ∃ y, ExecWithin m code (initial base k mem) y (22 * k + 4) ∧ y.mem = mem ∧
      y.regs status = (BitString.equivFin k (PackedFieldScan.bits mem base k)).val ∧
      y.regs value = (BitString.equivFin k (PackedFieldScan.bits mem (base + k) k)).val := by
  obtain ⟨a, ha, hm, hs, _, _⟩ := PackedFieldScan.exec base k mem
    (room.of_le (Nat.le_add_right ..)) width
  obtain ⟨c, hc, hcm, hv, _, _⟩ := PackedFieldScan.exec (base + k) k mem room width
  let regs := (PackedFieldScan.initial (base + k) k mem).regs
  have second : ExecWithin m PackedFieldScan.code ⟨regs, a.mem⟩ c (11 * k + 2) := by
    rw [hm]
    exact hc
  refine ⟨_, ((ha.banks_left regs).seq (second.banks_right a regs)).mono (by omega), hcm, ?_, ?_⟩
  · rw [Data.extend_regs_of_forall_ne c _ _ fun i =>
        (Fin.castAdd_ne_natAdd PackedFieldScan.value i).symm]
    simpa only [Data.banks, Fin.addCases_left] using hs
  · exact (Data.extend_regs_of_eq (Fin.natAdd_injective 8 8) c _ _ _ rfl).trans hv

/-- A column of the chronological prefix is the corresponding addressed physical word. -/
private theorem block_read {r k w base : ℕ} (mem : ℕ → ℕ) (before : BitString (tickWidth r k w))
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) (j : Fin (r + 2)) :
    PackedFieldScan.bits mem (base + j.val * k) k =
      BitString.block
        (before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) j := by
  funext b
  have hb := congrFun image (finProdFinEquiv (j, b))
  simpa only [PackedFieldScan.bits, BitString.block_apply, finProdFinEquiv_apply_val,
    Nat.mul_comm k j.val, Nat.add_comm b.val (j.val * k), Nat.add_assoc] using hb

/-- The native header is exactly the header used by the chronological transition. -/
theorem exec_row {m r k w : ℕ} (base : ℕ) (mem : ℕ → ℕ)
    (before : BitString (tickWidth r k w))
    (room : Fits m (base + k + k)) (width : k ≤ m)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    ∃ y, ExecWithin m code (initial base k mem) y (22 * k + 4) ∧ y.mem = mem ∧
      y.regs status = (rowPart before .status).val ∧
      y.regs value = (rowPart before .value).val := by
  obtain ⟨y, hy, hm, hs, hv⟩ := exec base mem room width
  have h₀ := block_read mem before image (0 : Fin (r + 2))
  have h₁ := block_read mem before image (0 : Fin (r + 1)).succ
  simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at h₀
  simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mul] at h₁
  refine ⟨y, hy, hm, ?_, ?_⟩
  · rw [hs, h₀]
    rfl
  · rw [hv, h₁]
    rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Header
