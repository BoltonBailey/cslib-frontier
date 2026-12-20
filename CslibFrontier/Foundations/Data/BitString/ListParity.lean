/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Parity of Boolean lists

Executable exclusive-or folding agrees with addition in the Boolean ring and with the existing
finite-tuple `Cslib.parityOn`. The empty word has parity zero. These bridges let list-based
programs reuse the finite-coordinate parity API without changing the mathematical relation.
`foldl_xor_sort_eq_sum` does the same for an exclusive-or fold over the sorted elements of a
finite set of names, and `foldl_xor_range` does the same over `List.range n`. Also provides basic
algebraic lemmas for `List.foldl xor` (`foldl_xor_init`, `foldl_xor_append`, `foldl_xor_eq_false`,
`foldl_xor_map_xor`, `foldl_xor_eq_countP_mod2`, `foldl_xor_map_and`).
-/

public section

namespace Cslib.BitString

/-- Exclusive or of every bit, with zero for the empty word. -/
@[expose] def wordParity (word : List Bool) : Bool := word.foldr Bool.xor false

@[simp] theorem wordParity_nil : wordParity [] = false := rfl

@[simp] theorem wordParity_cons (b : Bool) (word : List Bool) :
    wordParity (b :: word) = (b ^^ wordParity word) := rfl

/-- List parity is the sum in the existing Boolean ring. -/
theorem wordParity_eq_sum (word : List Bool) : wordParity word = word.sum := by
  induction word with
  | nil => rfl
  | cons b word ih => simp only [wordParity_cons, List.sum_cons, ih, Bool.add_eq_xor]

/-- Folding a finite tuple computes its existing finite-set parity. -/
theorem wordParity_ofFn {n : ℕ} (x : Fin n → Bool) :
    wordParity (List.ofFn x) = parityOn Finset.univ x := by
  induction n with
  | zero => simp [parityOn]
  | succ n ih =>
    rw [List.ofFn_succ, wordParity_cons, ih]
    simp only [parityOn_eq_sum, Fin.sum_univ_succ, Bool.add_eq_xor]

/-- The exclusive or of `g` over the sorted elements of `T` is the sum of `g` over `T`. -/
theorem foldl_xor_sort_eq_sum (g : ℕ → Bool) (T : Finset ℕ) :
    (T.sort (· ≤ ·)).foldl (fun acc y => acc ^^ g y) false = ∑ y ∈ T, g y := by
  change (T.sort (· ≤ ·)).foldl (fun acc y => acc + g y) 0 = ∑ y ∈ T, g y
  rw [← List.foldl_map, ← List.sum_eq_foldl, ← List.sum_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]

/-- `xor`-folding `g` over `0, …, n - 1` from `b` is `b` plus the sum of `g`. -/
theorem foldl_xor_range (g : ℕ → Bool) (b : Bool) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc ^^ g i) b = b + ∑ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Fin.sum_univ_castSucc, List.foldl_cons,
      List.foldl_nil, ← Bool.add_eq_xor, add_assoc]
    rfl

/-- Folding `xor` from an initial Boolean `b` splits off `b` on the left. -/
theorem foldl_xor_init (b : Bool) (l : List Bool) :
    l.foldl xor b = (b ^^ l.foldl xor false) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ a), ih a, Bool.xor_assoc]

/-- Folding `xor` over a concatenation equals the `xor` of the two folds. -/
theorem foldl_xor_append (l₁ l₂ : List Bool) :
    (l₁ ++ l₂).foldl xor false = (l₁.foldl xor false ^^ l₂.foldl xor false) := by
  rw [List.foldl_append, foldl_xor_init]

/-- Folding `xor` over a list of `false` values yields `false`. -/
theorem foldl_xor_eq_false {l : List Bool} (hl : ∀ b ∈ l, b = false) :
    l.foldl xor false = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, hl a List.mem_cons_self, Bool.false_xor]
    exact ih fun b hb => hl b (List.mem_cons_of_mem a hb)

/-- Pointwise XOR of two maps distributes over `List.foldl xor false`. -/
theorem foldl_xor_map_xor {α : Type*} (l : List α) (f g : α → Bool) :
    (l.map fun a => f a ^^ g a).foldl xor false =
      ((l.map f).foldl xor false ^^ (l.map g).foldl xor false) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init (f a ^^ g a), foldl_xor_init (f a), foldl_xor_init (g a), ih]
    cases f a <;> cases g a <;> cases (l.map f).foldl xor false <;>
      cases (l.map g).foldl xor false <;> rfl

/-- Folding `xor` over a list of Booleans equals parity of the number of `true` entries. -/
theorem foldl_xor_eq_countP_mod2 (l : List Bool) :
    l.foldl xor false = decide (l.countP id % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, Bool.false_xor, foldl_xor_init, ih, List.countP_cons]
    cases a
    · simp only [Bool.false_xor, id_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · simp only [Bool.true_xor, id_eq, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (l.countP id) with h | h <;> simp [Nat.add_mod, h]

/-- Distributing a constant Boolean `&&` across an XOR fold. -/
theorem foldl_xor_map_and (c : Bool) (l : List Bool) :
    (l.map (c && ·)).foldl xor false = (c && l.foldl xor false) := by
  cases c
  · exact foldl_xor_eq_false fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; rfl
  · simp

end Cslib.BitString
