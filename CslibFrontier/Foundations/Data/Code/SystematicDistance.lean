/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
import CslibFrontier.Foundations.Data.Code.Singleton

/-!
# The Singleton bound for systematic encoders

A systematic encoder with `k` message coordinates out of `n` has minimum distance at most
`n - k + 1`: changing one message symbol changes at most the `n - k` other coordinates besides it.
The alphabet may be infinite and the encoder need not be linear.

## Main results

* `Cslib.Code.minDist_range_le_of_systematic`: the bound, derived from
  `Cslib.Code.injOn_restrict_of_card_lt_add`.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], after Theorem 4.1, p. 94 (the
  Singleton bound; the systematic form here is a variant of it).
-/

public section

namespace Cslib.Code

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Systematic encoders have distance at most one plus the number of non-message positions.
The alphabet can be infinite and the encoder need not be linear. -/
theorem minDist_range_le_of_systematic {A : Type*} [DecidableEq A] [Nontrivial A]
    [Nonempty κ] {enc : (κ → A) → ι → A} (pos : κ → ι) (hs : ∀ m i, enc m (pos i) = m i) :
    minDist (Set.range enc) ≤ ((Fintype.card ι - Fintype.card κ + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have hinj : Function.Injective pos := fun i j h => by
    by_contra hij
    have h1 := hs (Function.update (fun _ => a) i b) i
    rw [h, hs, Function.update_self, Function.update_of_ne (Ne.symm hij)] at h1
    exact hab h1
  let emb : κ ↪ ι := ⟨pos, hinj⟩
  replace hs : ∀ m i, enc m (emb i) = m i := hs
  obtain ⟨j⟩ := ‹Nonempty κ›
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_embedding emb
  by_contra! h
  have hd : ((Fintype.card ι - Fintype.card κ + 1 + 1 : ℕ) : ℕ∞) ≤ minDist (Set.range enc) := by
    exact_mod_cast Order.add_one_le_of_lt h
  have hne := injOn_restrict_of_card_lt_add hd (S := (univ.erase j).map emb)
    (by rw [card_map, card_erase_of_mem (mem_univ _), card_univ]; omega)
    (Set.mem_range_self fun _ => a) (Set.mem_range_self (Function.update (fun _ => a) j b))
  have heq : enc (fun _ => a) = enc (Function.update (fun _ => a) j b) := hne (by
    ext ⟨i, hi⟩
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hi
    simp [hs, Function.update_of_ne (mem_erase.mp hl).1])
  exact hab (by simpa [hs] using congrFun heq (emb j))

end Cslib.Code
