/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt

/-!
# 1-indexed integer tape view

Represents a finite word `w : List Symbol` on 1-indexed integer tape cells `[1, w.length]` with
blank (`none`) everywhere else, together with append, erase, and `Turing.inputAt` agreement
lemmas.

## Main definitions

* `Turing.wordTape`: 1-indexed integer tape view of a list `w`.

## Main results

* `Turing.wordTape_nil`, `Turing.wordTape_zero`, `Turing.wordTape_at`, `Turing.wordTape_of_pos`,
  `Turing.wordTape_none`, `Turing.wordTape_eq_inputAt`: boundary and lookup identities.
* `Turing.wordTape_update_append`, `Turing.wordTape_update_append_nat`,
  `Turing.wordTape_take_erase`: append and cell-erasure updates.
-/

public section

namespace Turing

/-- Representation of a list `w` on 1-indexed integer tape cells `[1, w.length]` (`none` elsewhere).
-/
@[expose] def wordTape {Symbol : Type*} (w : List Symbol) (z : ℤ) : Option Symbol :=
  if 1 ≤ z ∧ z ≤ w.length then w[(z - 1).toNat]? else none

/-- `wordTape []` is blank everywhere. -/
theorem wordTape_nil {Symbol : Type*} : wordTape ([] : List Symbol) = fun _ => none := by
  funext z
  simp only [wordTape, List.length_nil]
  rw [ite_eq_right_iff]
  intro h
  omega

/-- `wordTape w` is blank at cell `0`. -/
theorem wordTape_zero {Symbol : Type*} (w : List Symbol) : wordTape w 0 = none := by
  simp only [wordTape, show ¬ ((1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ w.length) by omega, ↓reduceIte]

/-- Reading `wordTape w` at 1-indexed position `1 + i` (`i < w.length`) returns `some w[i]`. -/
theorem wordTape_at {Symbol : Type*} {w : List Symbol} {i : ℕ} (hi : i < w.length) :
    wordTape w (1 + i : ℤ) = some w[i] := by
  have h1 : 1 ≤ (1 + (i : ℤ)) ∧ (1 + (i : ℤ)) ≤ (w.length : ℤ) := by omega
  have h2 : (1 + (i : ℤ) - 1).toNat = i := by omega
  simp only [wordTape, h1, h2, and_self, ↓reduceIte, List.getElem?_eq_getElem hi]

/-- Reading `wordTape w` at natural position `p` (`1 ≤ p ≤ w.length`) returns `some w[p - 1]`. -/
theorem wordTape_of_pos {Symbol : Type*} (w : List Symbol) {p : ℕ}
    (hp : 1 ≤ p) (hle : p ≤ w.length) :
    wordTape w (p : ℤ) = some (w[p - 1]'(by omega)) := by
  have hp_eq : (p : ℤ) = 1 + ((p - 1 : ℕ) : ℤ) := by omega
  rw [hp_eq, wordTape_at (w := w) (i := p - 1) (by omega)]

/-- Reading `wordTape w` outside `[1, w.length]` returns `none`. -/
theorem wordTape_none {Symbol : Type*} {w : List Symbol} {z : ℤ}
    (hz : ¬ (1 ≤ z ∧ z ≤ w.length)) :
    wordTape w z = none :=
  ite_eq_right_iff.mpr fun h => absurd h hz

/-- On nonnegative integer cells `p : ℕ`, `wordTape w p` agrees with `inputAt w p`. -/
theorem wordTape_eq_inputAt {Symbol : Type*} (w : List Symbol) (p : ℕ) :
    wordTape w (p : ℤ) = inputAt w p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Int.natCast_zero, wordTape_zero, inputAt_zero]
  · by_cases hple : p ≤ w.length
    · rw [wordTape_of_pos w (by omega) hple, inputAt, ite_eq_right hp0,
        List.getElem?_eq_getElem (by omega : p - 1 < w.length)]
    · rw [wordTape_none (by omega), inputAt, ite_eq_right hp0,
        List.getElem?_eq_none (by omega : w.length ≤ p - 1)]

/-- Appending `b` at position `1 + w.length` extends `wordTape w` to `wordTape (w ++ [b])`. -/
theorem wordTape_update_append {Symbol : Type*} (w : List Symbol) (b : Symbol) :
    Function.update (wordTape w) (1 + (w.length : ℤ)) (some b) = wordTape (w ++ [b]) := by
  funext z
  by_cases hz : z = 1 + (w.length : ℤ)
  · subst hz
    rw [Function.update_self,
      wordTape_at (w := w ++ [b]) (i := w.length) (by
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _),
      List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton]
  · rw [Function.update_of_ne hz]
    simp only [wordTape, List.length_append, List.length_singleton, Int.natCast_add,
      Int.natCast_one]
    by_cases h1 : 1 ≤ z ∧ z ≤ (w.length : ℤ)
    · have h2 : 1 ≤ z ∧ z ≤ (w.length : ℤ) + 1 := ⟨h1.1, by omega⟩
      have hidx : (z - 1).toNat < w.length := by omega
      simp only [h1, h2, and_self, ↓reduceIte, List.getElem?_append_left hidx]
    · have h2 : ¬ (1 ≤ z ∧ z ≤ (w.length : ℤ) + 1) := by omega
      simp only [h1, h2, ↓reduceIte]

/-- Natural-index variant of `wordTape_update_append` for head position `(w.length + 1 : ℕ)`. -/
theorem wordTape_update_append_nat {Symbol : Type*} (w : List Symbol) (b : Symbol) :
    Function.update (wordTape w) ((w.length + 1 : ℕ) : ℤ) (some b) = wordTape (w ++ [b]) := by
  rw [Int.natCast_add, Int.natCast_one, Int.add_comm]
  exact wordTape_update_append w b

/-- Erasing cell `k + 1` of `wordTape (w.take (k + 1))` yields `wordTape (w.take k)`. -/
theorem wordTape_take_erase {Symbol : Type*} (w : List Symbol) {k : ℕ} :
    Function.update (wordTape (w.take (k + 1))) ((k + 1 : ℕ) : ℤ) none =
      wordTape (w.take k) := by
  by_cases hk : k < w.length
  · funext z
    by_cases hz : z = ((k + 1 : ℕ) : ℤ)
    · subst hz
      rw [Function.update_self, wordTape_none]
      simp only [List.length_take]
      omega
    · rw [Function.update_of_ne hz]
      by_cases h1 : 1 ≤ z ∧ z ≤ (k : ℤ)
      · have hlt1 : (z - 1).toNat < (w.take k).length := by
          simp only [List.length_take]
          omega
        have hlt2 : (z - 1).toNat < (w.take (k + 1)).length := by
          simp only [List.length_take]
          omega
        have h1z : z = 1 + ((z - 1).toNat : ℤ) := by omega
        rw [h1z, wordTape_at hlt1, wordTape_at hlt2, List.getElem_take, List.getElem_take]
      · have hlen1 : ¬ (1 ≤ z ∧ z ≤ ((w.take (k + 1)).length : ℤ)) := by
          simp only [List.length_take]
          omega
        have hlen2 : ¬ (1 ≤ z ∧ z ≤ ((w.take k).length : ℤ)) := by
          simp only [List.length_take]
          omega
        rw [wordTape_none hlen1, wordTape_none hlen2]
  · have hle : w.length ≤ k := by omega
    rw [List.take_of_length_le hle, List.take_of_length_le (Nat.le_succ_of_le hle)]
    have hnone : wordTape w ((k + 1 : ℕ) : ℤ) = none := wordTape_none (by omega)
    rw [← hnone, Function.update_eq_self]

end Turing
