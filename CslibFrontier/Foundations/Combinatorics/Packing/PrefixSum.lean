/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Laying out blocks in the order of their keys

Let blocks `j : J` of sizes `v j` carry keys `key j` in a linear order. Laying the blocks out one
after another in increasing key order, block `j` starts at its *offset*
`Cslib.Packing.offset v key j`, the total size of the blocks with smaller keys. When distinct
nonempty blocks have distinct keys, this layout is a bijection
`Cslib.Packing.pack : (Σ j, Fin (v j)) ≃ Fin (∑ i, v i)` sending the `a`-th unit of block `j`
to position `offset v key j + a` (`Cslib.Packing.val_pack_apply`). It is lexicographic: earlier
keys come first, and units of one block keep their order (`Cslib.Packing.pack_lt_pack_iff`).

Only nonempty blocks need distinct keys, so empty blocks may share a key with anything. For
`J = Fin m` ordered by itself this is Mathlib's `finSigmaFinEquiv`
(`Cslib.Packing.pack_id_eq_finSigmaFinEquiv`); the point of `pack` is an arbitrary index type
whose order is given by the keys.

## Main definitions

* `Cslib.Packing.offset`: where a block starts.
* `Cslib.Packing.pack`: the key-ordered layout.

## Main results

* `Cslib.Packing.offset_add_le_sum`, `Cslib.Packing.offset_add_le_offset`: blocks lie inside the
  layout and do not overlap.
* `Cslib.Packing.pack_lt_pack_iff`: the layout is lexicographic.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Routing.Control.Keys` (key order on `ℕ`)
-/

public section

namespace Cslib.Packing

open Finset

variable {J α : Type*} [Fintype J] [LinearOrder α] (v : J → ℕ) (key : J → α)

/-- The start of block `j` when the blocks of sizes `v` are laid out in increasing order of
`key`: the total size of the blocks whose key is smaller than that of `j`. -/
@[expose] def offset (j : J) : ℕ := ∑ i with key i < key j, v i

private theorem offset_add_le (j : J) (A : Finset J) (hA : ∀ i, key i ≤ key j → i ∈ A) :
    offset v key j + v j ≤ ∑ i ∈ A, v i := by
  classical
  have hs : insert j ({i | key i < key j} : Finset J) ⊆ A :=
    insert_subset (hA j le_rfl) fun i hi => hA i (mem_filter.mp hi).2.le
  have h := sum_le_sum_of_subset (f := v) hs
  rwa [sum_insert (by simp), add_comm] at h

/-- Every block ends inside the layout. -/
theorem offset_add_le_sum (j : J) : offset v key j + v j ≤ ∑ i, v i :=
  offset_add_le v key j univ fun i _ => mem_univ i

/-- A block ends before every block with a larger key starts. -/
theorem offset_add_le_offset {i j : J} (h : key i < key j) :
    offset v key i + v i ≤ offset v key j :=
  offset_add_le v key i _ fun _ hk => mem_filter.mpr ⟨mem_univ _, hk.trans_lt h⟩

/-- The position of a unit of a block in the key-ordered layout. -/
private def position (u : Σ j, Fin (v j)) : Fin (∑ i, v i) :=
  ⟨offset v key u.1 + u.2, (Nat.add_lt_add_left u.2.isLt _).trans_le (offset_add_le_sum v key _)⟩

private theorem position_lt_position {u z : Σ j, Fin (v j)} (h : key u.1 < key z.1) :
    position v key u < position v key z :=
  ((Nat.add_lt_add_left u.2.isLt _).trans_le (offset_add_le_offset v key h)).trans_le
    (Nat.le_add_right _ _)

variable {v key}

private theorem position_lt_position_iff (h : Set.InjOn key {j | v j ≠ 0})
    {u z : Σ j, Fin (v j)} :
    position v key u < position v key z ↔
      key u.1 < key z.1 ∨ u.1 = z.1 ∧ (u.2 : ℕ) < z.2 := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := z
  refine ⟨fun hlt => ?_, ?_⟩
  · rcases lt_trichotomy (key i) (key j) with hk | hk | hk
    · exact .inl hk
    · obtain rfl : i = j := h (Nat.zero_lt_of_lt a.isLt).ne' (Nat.zero_lt_of_lt b.isLt).ne' hk
      exact .inr ⟨rfl, (Nat.add_lt_add_iff_left).mp hlt⟩
    · exact absurd hlt (position_lt_position v key (u := ⟨j, b⟩) (z := ⟨i, a⟩) hk).not_gt
  · rintro (hk | ⟨rfl, hab⟩)
    · exact position_lt_position v key hk
    · exact Nat.add_lt_add_left hab _

/-- The layout of blocks of sizes `v` in increasing order of `key`, where distinct nonempty
blocks have distinct keys: the `a`-th unit of block `j` goes to position `offset v key j + a`. -/
noncomputable def pack (h : Set.InjOn key {j | v j ≠ 0}) : (Σ j, Fin (v j)) ≃ Fin (∑ i, v i) :=
  Equiv.ofBijective (position v key) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u z he => ?_, by simp⟩
    obtain ⟨i, a⟩ := u
    obtain ⟨j, b⟩ := z
    have h₁ := not_or.mp <| (position_lt_position_iff h).not.mp he.not_lt
    have h₂ := not_or.mp <| (position_lt_position_iff h).not.mp he.not_gt
    obtain rfl : i = j := h (Nat.zero_lt_of_lt a.isLt).ne' (Nat.zero_lt_of_lt b.isLt).ne'
      (le_antisymm (not_lt.mp h₂.1) (not_lt.mp h₁.1))
    simp only [true_and, not_lt] at h₁ h₂
    rw [Fin.ext (le_antisymm h₂.2 h₁.2)]

/-- The layout sends the `a`-th unit of block `j` to position `offset v key j + a`. -/
@[simp]
theorem val_pack_apply (h : Set.InjOn key {j | v j ≠ 0}) (u : Σ j, Fin (v j)) :
    (pack h u : ℕ) = offset v key u.1 + u.2 := by
  rw [pack, Equiv.ofBijective_apply]
  rfl

/-- The layout is lexicographic: a unit comes first if its block has the smaller key, or if
both lie in one block and it comes first there. -/
theorem pack_lt_pack_iff (h : Set.InjOn key {j | v j ≠ 0}) {u z : Σ j, Fin (v j)} :
    pack h u < pack h z ↔ key u.1 < key z.1 ∨ u.1 = z.1 ∧ (u.2 : ℕ) < z.2 :=
  position_lt_position_iff h

/-- With the identity ordering, the offset is the sum of the preceding block widths. -/
theorem offset_id_eq_sum {m : ℕ} (v : Fin m → ℕ) (i : Fin m) :
    offset v id i = ∑ j : Fin i.val, v (Fin.castLE i.isLt.le j) := by
  rw [show (∑ j : Fin i, v (Fin.castLE i.isLt.le j)) =
      ∑ j ∈ univ.map (Fin.castLEEmb i.isLt.le), v j by rw [sum_map]; rfl, offset]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_map, id]
  exact ⟨fun h => ⟨⟨j, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.isLt⟩

/-- For blocks indexed by `Fin m` in their own order, the layout is Mathlib's
`finSigmaFinEquiv`. -/
theorem pack_id_eq_finSigmaFinEquiv {m : ℕ} (v : Fin m → ℕ) :
    pack (key := id) (Set.injOn_id _) = finSigmaFinEquiv (n := v) := by
  ext u
  rw [val_pack_apply, finSigmaFinEquiv_apply, offset_id_eq_sum]

end Cslib.Packing
