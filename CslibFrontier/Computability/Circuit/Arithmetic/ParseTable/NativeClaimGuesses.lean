/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativePackedGuess
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedGuessHeader
public import CslibFrontier.Computability.WordRAM.ListArray

/-!
# The two packed draws of a local guard column

A five-word header describes the claim matrix followed by the guard array.
The first draw may overwrite its own header fields. Only the two fields for
the guard draw still need to be readable.

## Main definitions

* `draws` assembles both draws in one bank, reusing the header pointer.

## Main results

* `draws_weight` sums the continuation over all claim matrices and guard arrays.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail

open Cslib.WordRAM Cslib.WordRAM.GuessFrame.PackedWords
open Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.BinaryChoice

variable {r : ℕ}

/-- Each draw has a deterministic setup and a packed writer. -/
def draws (bank : Fin (2 + 8) ↪ Fin r) (pc : ℕ) : List (Jobs.Instruction .exact r) :=
  block bank Header.claims pc ++ block bank Header.guards (pc + Header.claims.size + code.size)

/-- Size of the two draws, independent of the contents of the header. -/
theorem draws_length (bank : Fin (2 + 8) ↪ Fin r) (pc : ℕ) :
    (draws bank pc).length =
      Header.claims.size + code.size + (Header.guards.size + code.size) := by
  simp only [draws, List.length_append, block_length]

/-- Each pair of assignments contributes once to the job mass. The continuation
sees the two installations in order, with all registers outside the bank unchanged. -/
theorem draws_weight {M : Type*} [AddCommMonoid M]
    {w pc fuel budget addr base n d guardBase g : ℕ}
    (program : List (Jobs.Instruction .exact r)) (x : Data r)
    (bank : Fin (2 + 8) ↪ Fin r) (f : Option (JobPath r) → M)
    (weight : (Fin n → BitString d) → (Fin g → BitString 1) → M)
    (placed : Cslib.Program.Contains program pc (draws bank pc))
    (hp : x.regs (bank 0) = addr)
    (header : Block.HoldsList addr [base, n, d, guardBase, g] x.mem)
    (safe : ∀ i, addr + 3 ≤ i → i ≤ addr + 4 → i < base ∨ base + n ≤ i)
    (width : d ≤ w) (room : Fits w (addr + 4))
    (claimsFit : Fits w (base + n)) (guardsFit : Fits w (guardBase + g))
    (clock : 14 + ticks d n + (12 + ticks 1 g + budget) ≤ fuel)
    (cont : ∀ (a : Fin n → BitString d) (b : Fin g → BitString 1) (z : Data r) (t : ℕ),
      budget ≤ t → z.mem = install (install x.mem base a) guardBase b →
      z.regs (bank 0) = addr → (∀ i, (∀ j, bank j ≠ i) → z.regs i = x.regs i) →
      jobMass w program f t (pc + (draws bank pc).length) z = weight a b) :
    jobMass w program f fuel pc x = ∑ a, ∑ b, weight a b := by
  change Block.HoldsList addr ([base, n, d] ++ [guardBase, g]) x.mem at header
  obtain ⟨claims, guards⟩ := Block.holdsList_append_iff.mp header
  unfold draws at placed
  have second := placed.append_right
  rw [block_length, ← Nat.add_assoc] at second
  refine block_weight program x bank Header.claims f (fun a => ∑ b, weight a b)
    placed.append_left width claimsFit clock ?_ ?_
  · rw [hp]
    exact Header.claims_exec (x.comap bank) hp claims (room.of_le (by omega))
  intro a y u hu mem ptr frame
  have guardHeader : Block.HoldsList (addr + 3) [guardBase, g] y.mem := by
    apply guards.frame
    intro i lo hi
    rw [mem]
    exact install_outside _ _ _ (safe i lo (by simp at hi; omega))
  have one : 1 ≤ w := Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.mp (room.of_le (by omega)))
  refine block_weight program y bank Header.guards f (weight a) second one guardsFit hu ?_ ?_
  · rw [ptr, hp]
    exact Header.guards_exec (y.comap bank) (ptr.trans hp) guardHeader room
  intro b z t ht zm zp keep
  have finish := cont a b z t ht (by rw [zm, mem]) (zp.trans (ptr.trans hp))
    (fun i hi => (keep i hi).trans (frame i hi))
  simpa only [draws_length, Nat.add_assoc] using finish

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail
