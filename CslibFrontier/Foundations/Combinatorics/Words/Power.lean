/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Powers of finite words

The `p`-th power `u ^ p = u ++ u ++ ⋯ ++ u` of a finite word `u : List α`, with its basic
normal forms. Shared by the infinite-word developments (Thue–Morse, Fibonacci, Morse–Hedlund,
Shirshov) and by primitive words.

## Main definitions

* `Cslib.Combinatorics.Words.wordPow`: `p`-fold concatenation `u ^ p` of a finite word `u`.

## Main results

* `Cslib.Combinatorics.Words.wordPow_length`: `|u ^ p| = p |u|`.
* `Cslib.Combinatorics.Words.wordPow_mul`: powers of powers, `u ^ (m n) = (u ^ m) ^ n`.
* `Cslib.Combinatorics.Words.wordPow_map`, `Cslib.Combinatorics.Words.wordPow_flatMap`,
  `Cslib.Combinatorics.Words.wordPow_singleton`, `Cslib.Combinatorics.Words.wordPow_getElem`:
  mapping, morphic images, powers of letters and indexing.
-/

public section

namespace Cslib.Combinatorics.Words

variable {α β : Type*}

/-- `p`-fold concatenation `u ^ p = u ++ u ++ ⋯ ++ u` of a finite word `u : List α`. -/
@[expose] def wordPow (u : List α) (p : ℕ) : List α :=
  (List.replicate p u).flatten

/-- Length of a finite word power. -/
theorem wordPow_length (u : List α) (p : ℕ) : (wordPow u p).length = p * u.length := by
  simp [wordPow]

/-- Powers of powers: `u ^ (m n) = (u ^ m) ^ n`. -/
theorem wordPow_mul (u : List α) (m n : ℕ) : wordPow u (m * n) = wordPow (wordPow u m) n := by
  rw [wordPow, wordPow, wordPow, Nat.mul_comm, ← List.flatten_replicate_replicate,
    List.flatten_flatten, List.map_replicate]

/-- Mapping a function across a finite word power. -/
theorem wordPow_map (f : α → β) (u : List α) (p : ℕ) :
    (wordPow u p).map f = wordPow (u.map f) p := by
  simp [wordPow, List.map_flatten, List.map_replicate]

/-- Flat-mapping a morphism across a finite word power. -/
theorem wordPow_flatMap (f : α → List β) (u : List α) (p : ℕ) :
    (wordPow u p).flatMap f = wordPow (u.flatMap f) p := by
  induction p with
  | zero => simp [wordPow]
  | succ p ih =>
    simp only [wordPow, List.replicate_succ, List.flatten_cons, List.flatMap_append] at ih ⊢
    rw [ih]

/-- A finite power of a singleton list equals `List.replicate`. -/
theorem wordPow_singleton (a : α) (p : ℕ) : wordPow [a] p = List.replicate p a := by
  induction p with
  | zero => rfl
  | succ m ih =>
    simp only [wordPow, List.replicate_succ, List.flatten_cons, List.singleton_append] at ih ⊢
    rw [ih]

/-- Indexing into a finite word power reduces modulo the base word's length. -/
theorem wordPow_getElem {u : List α} (hu : 0 < u.length) :
    ∀ (m j : ℕ) (hj : j < (wordPow u m).length),
      (wordPow u m)[j]'hj = u[j % u.length]'(Nat.mod_lt j hu)
  | 0, j, hj => by simp [wordPow] at hj
  | m + 1, j, hj => by
    have hsplit : wordPow u (m + 1) = u ++ wordPow u m := by
      simp [wordPow, List.replicate_succ]
    have hj' : j < (u ++ wordPow u m).length := hsplit ▸ hj
    have h1 : (wordPow u (m + 1))[j]'hj = (u ++ wordPow u m)[j]'hj' := by simp [hsplit]
    rw [h1]
    by_cases hlt : j < u.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      rw [wordPow_getElem hu m (j - u.length) (by rw [List.length_append] at hj'; omega)]
      congr 1
      have heq : j = u.length + (j - u.length) := by omega
      conv_rhs => rw [heq, Nat.add_mod_left]

end Cslib.Combinatorics.Words
