/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.LastOccurrence
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time last occurrence lookup

The search takes a unary scan bound and list entries in any chosen natural-number encoding.
It returns an optional unary index using the silent option encoding.

## Main results

* `Cslib.ForMathlib.List.computableInPolyTime_lastOcc`: native polynomial-time last occurrence
  lookup.
-/

public section

open List

namespace Cslib.ForMathlib.List

open Turing.MultiTapeTM ComputableInPolyTime

/-- Search for a label in polynomial time in the encoded list and the unary bound. -/
theorem computableInPolyTime_lastOcc {α : Type} {inp : α ↪ List Bool} {enc : ℕ ↪ List Bool}
    {qs : α → List ℕ} {j p : α → ℕ}
    (hqs : ComputableInPolyTime qs inp (encList enc))
    (hj : ComputableInPolyTime j inp enc) (hp : ComputableInPolyTime p inp encUnary) :
    ComputableInPolyTime (fun a => lastOcc (qs a) (j a) (p a)) inp (encSilentOption encUnary) := by
  polytime [lastOcc]

end Cslib.ForMathlib.List
