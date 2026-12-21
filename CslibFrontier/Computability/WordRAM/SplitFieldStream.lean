/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.PackedFieldStream
public import CslibFrontier.Computability.WordRAM.RegisterBanks
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Packing consecutive bit fields into two separate output intervals

Two copies of the field packer share the bit tape. The first packs a prefix
of whole fields and the second packs the remaining fields. Memory in the gap
between the outputs is preserved.
-/

public section

namespace Cslib.WordRAM.PackedFieldStream

/-- Pack the prefix and suffix in disjoint register banks. -/
def splitCode : Code .exact 28 := code.followedBy code

/-- Initialize the two readers at a distance of `m * b` bit cells. -/
@[expose] def splitInitial (src g r m n b : ℕ) (mem : ℕ → ℕ) : Data 28 :=
  (initial src g m b mem).banks (initial (src + m * b) r n b mem).regs

/-- Pack all fields in order and frame memory outside the two numeric outputs. -/
theorem exec_split {m n b w : ℕ} (src g r : ℕ) (tape : BitString ((m + n) * b)) (mem : ℕ → ℕ)
    (two : Fits w 2) (width : b ≤ w) (sep : src + (m + n) * b ≤ g) (splitOut : g + m ≤ r)
    (room : Fits w (r + n)) (reads : ∀ j, mem (src + j.val) = (tape j).toNat) :
    let words := fun i : Fin (m + n) => BitString.equivFin b (BitString.block tape i)
    ∃ y, ExecWithin w splitCode (splitInitial src g r m n b mem) y ((m + n) * (11 * b + 16) + 4) ∧
      (∀ j : Fin m, y.mem (g + j.val) = (words (Fin.castAdd n j)).val) ∧
      (∀ j : Fin n, y.mem (r + j.val) = (words (Fin.natAdd m j)).val) ∧
      ∀ k, (k < g ∨ g + m ≤ k) → (k < r ∨ r + n ≤ k) → y.mem k = mem k := by
  intro words
  let field := BitString.block tape
  have get (i : Fin (m + n)) (j : Fin b) :
      mem (src + i.val * b + j.val) = (field i j).toNat := by
    have h := reads (finProdFinEquiv (i, j))
    have addr : src + i.val * b + j.val = src + (finProdFinEquiv (i, j)).val := by
      rw [finProdFinEquiv_apply_val]
      ac_rfl
    exact (congrArg mem addr).trans h
  have span : src + m * b + n * b ≤ g := by simpa only [Nat.add_mul, Nat.add_assoc] using sep
  have below : g ≤ r := (Nat.le_add_right ..).trans splitOut
  obtain ⟨a, packG, first, frame₁⟩ := PackedFieldStream.exec src g (fun i =>
    field (Fin.castAdd n i))
    mem two width (by omega) (room.of_le (splitOut.trans (Nat.le_add_right ..)))
    (fun i => get (Fin.castAdd n i))
  obtain ⟨z, packR, last, frame₂⟩ := PackedFieldStream.exec (src + m * b) r
    (fun i => field (Fin.natAdd m i)) a.mem two width (span.trans below) room (by
      intro i j
      have scaled : i.val * b + j.val < n * b := by
        simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using
          (finProdFinEquiv (i, j)).isLt
      rw [frame₁ _ (.inl (by omega))]
      have h := get (Fin.natAdd m i) j
      simpa only [Fin.val_natAdd, Nat.add_mul, Nat.add_assoc] using h)
  obtain ⟨y, run, eq⟩ := packG.followedBy packR rfl
  have contents : y.mem = z.mem := congrArg Data.mem eq
  refine ⟨y, run.mono (by simp only [Nat.add_mul]; omega), ?_, ?_, ?_⟩
  · intro i
    rw [contents, frame₂ _ (.inl ((Nat.add_lt_add_left i.isLt g).trans_le splitOut)), first]
  · intro i
    rw [contents, last]
  · intro k gOut rOut
    rw [contents, frame₂ k rOut, frame₁ k gOut]

end Cslib.WordRAM.PackedFieldStream
