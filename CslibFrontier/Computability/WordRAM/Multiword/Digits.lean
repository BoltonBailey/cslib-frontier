/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword

/-!
# Little-endian register digits

The digit value and boundedness predicates do not depend on an arithmetic routine or a
workspace layout. They apply to any register count, including an empty register file.

## Main definitions

* `Cslib.WordRAM.Multiword.value`: reconstruct a natural number from little-endian digits.
* `Cslib.WordRAM.Multiword.Bounded`: every listed register holds a digit below the radix.

## Main results

* `Cslib.WordRAM.Multiword.value_congr`: the value depends only on the listed registers.
* `Cslib.WordRAM.Multiword.value_eq_zero_of_forall`, `Cslib.WordRAM.Multiword.value_eq_zero_iff`:
  characterizations of zero-valued digit lists.
* `Cslib.WordRAM.Multiword.value_append`, `Cslib.WordRAM.Multiword.value_singleton`,
  `Cslib.WordRAM.Multiword.value_lt_pow`: concatenation, singleton, and capacity bounds.
* `Cslib.WordRAM.Multiword.bounded_zero_of_forall`, `Cslib.WordRAM.Multiword.bounded_mono`:
  monotonicity and zero-digit bounds.
-/

public section

namespace Cslib.WordRAM.Multiword

variable {r : ℕ}

/-- The value of a little-endian register list. -/
@[expose] def value (β : ℕ) (x : Data r) (ds : List (Fin r)) : ℕ :=
  Nat.ofDigits β (ds.map x.regs)

/-- An empty digit list has value zero. -/
@[simp, scoped grind =] theorem value_nil (β : ℕ) (x : Data r) : value β x [] = 0 := rfl

/-- Prepending a register adjoins its digit as the low digit. -/
theorem value_cons (β : ℕ) (x : Data r) (d : Fin r) (ds : List (Fin r)) :
    value β x (d :: ds) = x.regs d + β * value β x ds := rfl

/-- The value of a digit list depends only on the registers it lists. -/
theorem value_congr {β : ℕ} {x y : Data r} {ds : List (Fin r)}
    (h : ∀ i ∈ ds, x.regs i = y.regs i) : value β x ds = value β y ds :=
  congrArg (Nat.ofDigits β) (List.map_congr_left h)

/-- A digit list whose registers are all zero has value zero. -/
theorem value_eq_zero_of_forall {β : ℕ} {x : Data r} {ds : List (Fin r)}
    (h : ∀ i ∈ ds, x.regs i = 0) : value β x ds = 0 := by
  rw [value, List.map_congr_left (g := fun _ => 0) h, List.map_const',
    Nat.ofDigits_replicate_zero]

/-- Every register in a digit list contains a radix digit. -/
@[expose] def Bounded (β : ℕ) (x : Data r) (ds : List (Fin r)) : Prop :=
  ∀ i ∈ ds, x.regs i < β

/-- An empty digit list is vacuously bounded. -/
@[simp] theorem bounded_nil (β : ℕ) (x : Data r) : Bounded β x [] :=
  fun _ h => nomatch h

/-- A non-empty digit list is bounded iff its head digit and tail are bounded. -/
@[simp, scoped grind =] theorem bounded_cons (β : ℕ) (x : Data r) (d : Fin r) (ds : List (Fin r)) :
    Bounded β x (d :: ds) ↔ x.regs d < β ∧ Bounded β x ds := by
  simp [Bounded]

/-- Concatenating two digit lists is bounded iff both parts are bounded. -/
@[simp, scoped grind =] theorem bounded_append (β : ℕ) (x : Data r) (as bs : List (Fin r)) :
    Bounded β x (as ++ bs) ↔ Bounded β x as ∧ Bounded β x bs := by
  simp only [Bounded, List.mem_append, or_imp, forall_and]

/-- Extract the digit bound of any member of a bounded register list. -/
theorem Bounded.lt_of_mem {β : ℕ} {x : Data r} {ds : List (Fin r)}
    (h : Bounded β x ds) {i : Fin r} (hi : i ∈ ds) : x.regs i < β :=
  h i hi

scoped grind_pattern Bounded.lt_of_mem => Bounded β x ds, i ∈ ds

/-- A bounded digit list reconstructs a value strictly below `β ^ ds.length`. -/
theorem value_lt_pow {β : ℕ} {x : Data r} {ds : List (Fin r)}
    (hd : Bounded β x ds) : value β x ds < β ^ ds.length := by
  simpa only [value, List.length_map] using
    Nat.ofDigits_lt_base_pow_length_of_pos (ds.map x.regs) (List.forall_mem_map.mpr hd)

/-- Concatenating two little-endian digit lists shifts the high list by `β ^ as.length`. -/
theorem value_append (β : ℕ) (x : Data r) (as bs : List (Fin r)) :
    value β x (as ++ bs) = value β x as + β ^ as.length * value β x bs := by
  simp only [value, List.map_append, Nat.ofDigits_append, List.length_map]

/-- A singleton digit list has the value of its sole register. -/
theorem value_singleton (β : ℕ) (x : Data r) (d : Fin r) :
    value β x [d] = x.regs d := by
  simp only [value, List.map_singleton, Nat.ofDigits_singleton]

/-- For positive radix, a digit list has value zero iff every listed register is zero. -/
theorem value_eq_zero_iff {β : ℕ} (hβ : 0 < β) {x : Data r} {ds : List (Fin r)} :
    value β x ds = 0 ↔ ∀ d ∈ ds, x.regs d = 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [value_cons, Nat.add_eq_zero_iff, mul_eq_zero, ih]
    simp [hβ.ne']

/-- Registers that are all zero are bounded below any positive radix. -/
theorem bounded_zero_of_forall {β : ℕ} (hβ : 0 < β) {x : Data r} {ds : List (Fin r)}
    (h : ∀ d ∈ ds, x.regs d = 0) : Bounded β x ds :=
  fun d hd => (h d hd).symm ▸ hβ

/-- Digit boundedness is preserved when passing to a sublist/subset of registers. -/
theorem bounded_mono {β : ℕ} {x : Data r} {as bs : List (Fin r)}
    (h : Bounded β x bs) (hsub : as ⊆ bs) : Bounded β x as :=
  fun i hi => h i (hsub hi)

end Cslib.WordRAM.Multiword
