/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import CslibFrontier.Init

/-!
# Input-tape lookups and movement

Position `0` is the blank left end cell and position `q + 1` holds `x[q]`. The lookup is blank
exactly at `0` and beyond `x.length`. A bounded input head moves between the two end cells.

## Main definitions

* `Turing.inputAt`, `Turing.MultiTapeTM.inputSymbolAt`: readings at natural-number and bounded
  positions.
* `Turing.moveInputPosNat`: `Turing.moveInputPos` on positions as natural numbers.

## Main results

* `Turing.Cfg.inputSymbol_eq_inputAt`, `Turing.MultiTapeTM.inputSymbol_eq_inputSymbolAt`:
  `Cfg.inputSymbol` agrees with `inputAt` and `inputSymbolAt`.
* `Turing.inputAt_eq_getD`, `Turing.inputAt_eq_none_iff`, `Turing.inputAt_eq_some_iff`:
  list-indexing formula, blank end-cell characterization, and data-cell readings.
* `Turing.val_moveInputPos_eq_moveInputPosNat`, `Turing.le_add_one_of_moveInputPosNat_eq`:
  natural-number movement agrees with bounded movement and moves by at most one cell.
* `Turing.MultiTapeTM.val_moveInputPos_neg`, `Turing.MultiTapeTM.val_moveInputPos_pos`: a move
  left or right stops at the corresponding end cell.
-/

public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*}

/-- The symbol at position `j` of an input tape holding `x`: positions `0` and `x.length + 1` are
the blank end cells, and position `j + 1` holds `x[j]`. -/
@[expose] def inputAt (x : List Symbol) (j : ℕ) : Option Symbol := if j = 0 then none else x[j - 1]?

/-- Reading the input tape of a configuration agrees with `inputAt` at its input head position. -/
theorem Cfg.inputSymbol_eq_inputAt {input : List Symbol} (cfg : Cfg k Symbol State input) :
    cfg.inputSymbol = inputAt input cfg.inputPos.val := by
  have hlt := cfg.inputPos.isLt
  by_cases h : cfg.inputPos.val = 0 ∨ cfg.inputPos.val = input.length + 1
  · rw [inputSymbol_eq_none_of_boundary h]
    rcases h with h | h <;> simp [inputAt, h]
  · push Not at h
    have hlt' : cfg.inputPos.val - 1 < input.length := by omega
    rw [inputSymbolInner (cfg.inputPos.val - 1) (by omega) hlt']
    simp [inputAt, h.1, List.getElem?_eq_getElem hlt']

variable (x : List Symbol)

/-- Position `0` is the blank left end cell. -/
@[simp]
theorem inputAt_zero : inputAt x 0 = none := rfl

/-- Position `q + 1` holds the `q`-th input symbol. -/
@[simp]
theorem inputAt_succ (q : ℕ) : inputAt x (q + 1) = x[q]? := rfl

/-- Read the input as a list with an initial blank and a blank default. -/
theorem inputAt_eq_getD (j : ℕ) : inputAt x j = (none :: x.map some).getD j none := by
  cases j with
  | zero => rfl
  | succ q =>
    rw [inputAt_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[q]? <;> rfl

/-- The input tape is blank at the left end cell and beyond the input. -/
theorem inputAt_eq_none_iff (j : ℕ) : inputAt x j = none ↔ j = 0 ∨ x.length < j := by
  cases j with
  | zero => simp
  | succ q => simp only [inputAt_succ, List.getElem?_eq_none_iff]; omega

/-- The input tape holds `s` at `j` exactly when `j = q + 1` with `x[q] = s`. -/
theorem inputAt_eq_some_iff {s : Symbol} (j : ℕ) :
    inputAt x j = some s ↔ ∃ q, j = q + 1 ∧ x[q]? = some s := by
  cases j with
  | zero => simp
  | succ q => simp

/-- The input head position after a move `d` from position `j`, on an input of length `n`: the
head is clamped to `0, …, n + 1`. This is `Turing.moveInputPos` on positions as natural numbers. -/
@[expose] def moveInputPosNat (n j : ℕ) (d : SignType) : ℕ :=
  (min ((n : ℤ) + 1) (max 0 ((j : ℤ) + (d : ℤ)))).toNat

/-- The bounded input-head move `moveInputPos` agrees on values with `moveInputPosNat`. -/
theorem val_moveInputPos_eq_moveInputPosNat {n : ℕ} (pos : Fin (n + 2)) (d : SignType) :
    (moveInputPos pos d).val = moveInputPosNat n pos.val d := by
  have h := val_moveInputPos_eq pos d
  simp only [moveInputPosNat]
  omega

/-- A position on the input tape is reached by one move only from a neighbouring position. -/
theorem le_add_one_of_moveInputPosNat_eq {n j j' : ℕ} {d : SignType} (hj' : j' < n + 2)
    (h : moveInputPosNat n j' d = j) : j - 1 ≤ j' ∧ j' ≤ j + 1 := by
  subst h
  rcases d with _ | _ | _ <;>
    simp only [moveInputPosNat, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;> omega

namespace MultiTapeTM

/-- The symbol at position `p` of the input tape holding `input`: blank at both ends. -/
@[expose] def inputSymbolAt (input : List Symbol) (p : Fin (input.length + 2)) :
    Option Symbol :=
  if p.val = 0 then none else input[p.val - 1]?

variable {input : List Symbol}

/-- Reading the input tape of a configuration agrees with `inputSymbolAt` at its input position. -/
lemma inputSymbol_eq_inputSymbolAt (c : Cfg k Symbol State input) :
    c.inputSymbol = inputSymbolAt input c.inputPos :=
  c.inputSymbol_eq_inputAt

-- The two movement lemmas below are from crei:crei/tidy-universal @9cce4cc7,
-- previously vendored in `Plumbing/WhileInput`.

/-- A move to the left stops at the blank before the input. -/
@[simp] lemma val_moveInputPos_neg {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p (-1)).val = p.val - 1 := by
  have := val_moveInputPos_eq p (-1)
  simp only [SignType.coe_neg, SignType.coe_one] at this
  omega

/-- A move to the right stops at the blank after the input. -/
@[simp] lemma val_moveInputPos_pos {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p 1).val = min (p.val + 1) (n + 1) := by
  have := val_moveInputPos_eq p 1
  simp only [SignType.coe_one] at this
  omega

end MultiTapeTM

end Turing
