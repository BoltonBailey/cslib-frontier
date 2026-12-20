/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Mathlib.Data.List.Lex
import CslibFrontier.Foundations.Data.List.Lex
import CslibFrontier.Tactic.PolyTime

/-!
# Lexicographic comparison of bit strings in polynomial time

Mathlib's lexicographic order on `List Bool` (`false < true`, and a proper prefix comes first) is
decidable in polynomial time on raw bit strings (`encBits`): find the first position where the
strings differ, and compare there, or compare the lengths if there is none.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.bits_lex_le`: `decide (x ≤ y)` for the lexicographic
  order on bit strings is polynomial-time.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.ForMathlib.List (isPrefix_le cons_le_cons_iff')

/-- Lexicographic comparison: at the first position where `x` and `y` differ, `x ≤ y` when `x`
has `false`; if they agree up to the shorter length, `x ≤ y` when `x` is no longer. -/
private def lexLe (x y : List Bool) : Bool :=
  ((x.zip y).find? fun p => p.1 != p.2).elim (decide (x.length ≤ y.length)) fun p => !p.1

private theorem lexLe_eq_decide (x y : List Bool) : lexLe x y = decide (x ≤ y) := by
  induction x generalizing y with
  | nil => simp [lexLe, isPrefix_le List.nil_prefix]
  | cons a x ih =>
    cases y with
    | nil => simp [lexLe, not_le.mpr (show [] < a :: x from List.Lex.nil)]
    | cons b y =>
      rw [Bool.eq_iff_iff, decide_eq_true_iff, cons_le_cons_iff',
        ← decide_eq_true_iff (p := x ≤ y), ← ih y]
      simp only [lexLe, List.zip_cons_cons, List.find?_cons, List.length_cons,
        Nat.add_le_add_iff_right]
      cases a <;> cases b <;> simp

/-- **Lexicographic comparison of bit strings** is polynomial-time. -/
theorem ComputableInPolyTime.bits_lex_le :
    ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 ≤ p.2))
      (encProd encBits encBits) encBool := by
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.zip p.2)
      (encProd encBits encBits) (encList (encProd encBool encBool)) :=
    (zip encBool encBool).comp
      ((bitsToList.comp (fst encBits encBits)).prod (bitsToList.comp (snd encBits encBits)))
  exact (by polytime [lexLe] : ComputableInPolyTime
    (fun p : List Bool × List Bool => lexLe p.1 p.2)
    (encProd encBits encBits) encBool).of_enc_eq fun p =>
    congrArg encBool (lexLe_eq_decide p.1 p.2).symm

end Turing.MultiTapeTM
