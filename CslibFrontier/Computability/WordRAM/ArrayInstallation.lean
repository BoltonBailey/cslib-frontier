/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.ArrayAppend
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Composing framed array writes

## Main results

* `eq_installPrefix_iff` identifies a finite installation by its contents
  and the memory outside the destination.
* `installPrefix_append` combines two adjacent writes into one.
  Either array can be empty.
-/

public section

namespace Cslib.WordRAM.ScratchInput

/-- The installed memory is uniquely specified by the realized array
and preservation of every address outside the block. -/
theorem eq_installPrefix_iff {base n : ℕ} {mem out : ℕ → ℕ} {xs : Fin n → ℕ} :
    out = installPrefix mem ((List.ofFn xs).getD · 0) base n ↔
      (Block.mk base n).Realizes out xs ∧
      ∀ a, a < base ∨ base + n ≤ a → out a = mem a := by
  have read (i : Fin n) :
      installPrefix mem ((List.ofFn xs).getD · 0) base n (base + i.val) = xs i := by
    rw [installPrefix_read i.isLt]
    exact List.getD_ofFn xs i 0
  constructor
  · rintro rfl
    exact ⟨read, fun _ h => installPrefix_outside h⟩
  · rintro ⟨contents, frame⟩
    funext a
    by_cases h : a < base ∨ base + n ≤ a
    · exact (frame a h).trans (installPrefix_outside h).symm
    let i : Fin n := ⟨a - base, by omega⟩
    have eq := (contents i).trans (read i).symm
    simpa only [Block.read, i, Nat.add_sub_of_le (show base ≤ a by omega)] using eq

/-- Install the second array at the end of the first. The equality includes
addresses before and after the combined destination. -/
theorem installPrefix_append {n m : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (xs : Fin n → ℕ) (ys : Fin m → ℕ) :
    installPrefix (installPrefix mem ((List.ofFn xs).getD · 0) base n)
      ((List.ofFn ys).getD · 0) (base + n) m =
    installPrefix mem ((List.ofFn (Fin.append xs ys)).getD · 0) base (n + m) := by
  let mid := installPrefix mem ((List.ofFn xs).getD · 0) base n
  have first := (eq_installPrefix_iff (mem := mem) (base := base) (xs := xs)).mp rfl
  have second := (eq_installPrefix_iff (mem := mid) (base := base + n) (xs := ys)).mp rfl
  refine eq_installPrefix_iff.mpr ⟨Block.realizes_append_iff.mpr ⟨?_, second.1⟩, ?_⟩
  · exact fun i => (second.2 _ (.inl (Nat.add_lt_add_left i.isLt base))).trans (first.1 i)
  · exact fun a h => (second.2 a (by omega)).trans (first.2 a (by omega))

end Cslib.WordRAM.ScratchInput
