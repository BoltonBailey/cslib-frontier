/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile

/-!
# The operand of a copy line as a compiled expression

The value operand of a copy line (`copyDigits`) is the value of a row times the copy weight: one
for the primary copy, and otherwise the copy cutoff of the maximum of the detectors of the first
`rounds` rounds. Its expression `copyExpr` is plain, with the value leaf `none` and the detector
leaves `some l` for `l < rounds`, so it is compiled into one procedure per node
(`Turing.CounterProgram.WithCalls.Digits.Compiled`), with the leaves answered by a row procedure
and by the detector procedures.

## Main results

* `plain_copyExpr`, `valid_copyExpr`: the copy expression is plain with the leaves `none` and,
  for a copy other than the primary one, `some l` for `l < rounds`, and normalized for normalized
  leaves.
* `copyDigits_digitProc`: the compiled copy expression answers the copy digits.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

/-- The copy expression is plain with the value leaf, and the detector leaves below `rounds` for
a copy other than the primary one. -/
theorem plain_copyExpr (primary : Bool) (rounds : ℕ) :
    (copyExpr primary rounds).Plain fun o => ∀ l, o = some l → primary = false ∧ l < rounds := by
  cases primary
  · exact ⟨(fun l hl => nomatch hl),
      (plain_exprϕ_exprρ_exprγ_exprκ 0 (plain_detectorMaxExpr rounds)).2.2.2.mono
        fun o ⟨l, hl, ho⟩ l' hl' => ⟨rfl, by rw [ho] at hl'; cases hl'; exact hl⟩⟩
  · exact ⟨(fun l hl => nomatch hl), trivial⟩

/-- The copy expression is normalized if the value is, and the detectors below `rounds` are for
a copy other than the primary one. -/
theorem valid_copyExpr {a : Option ℕ → ℝ} (primary : Bool) {rounds : ℕ} (hv : |a none| ≤ 1)
    (hd : primary = false → ∀ l < rounds, |a (some l)| ≤ 1) :
    (copyExpr primary rounds).Valid a := by
  cases primary
  · exact ⟨hv, (exprκ_spec 0 (valid_detectorMaxExpr rounds (hd rfl))).1⟩
  · exact ⟨hv, le_rfl, Nat.one_pos⟩

variable {P : Turing.CounterProgram.WithCalls} {w : List Bool} {W G : ℕ}

/-- **The compiled copy.** Let the nodes of the copy expression be compiled with the value leaf
answered by procedure `lv` and the detector leaf `l` by procedure `ld l`. If these answer
normalized digits of the value and, for a copy other than the primary one, of the detectors below
`rounds` at the places up to `J` within the budget `D * t + b`, then the root answers the copy
digits at the places up to `J'`, with the room `exprNeed (copyExpr primary rounds)`, within the
budget `D * t + (b + exprCost D (copyExpr primary rounds))`. -/
theorem copyDigits_digitProc {pl J J' D b B lv : ℕ} {ix : List ℕ → ℕ} {ld : ℕ → ℕ}
    {Ok : List ℕ → Prop} {value : List ℕ → ℕ → Dig} {detector : List ℕ → ℕ → ℕ → Dig}
    (primary : Bool) (rounds : ℕ)
    (hc : Compiled P pl ix (fun o => o.elim lv ld) [] (copyExpr primary rounds))
    (hvalue : DigitProc P w W G pl lv Ok (fun g t => (value g t).val) J D b)
    (hdet : primary = false → ∀ l < rounds,
      DigitProc P w W G pl (ld l) Ok (fun g t => (detector g l t).val) J D b)
    (hvn : ∀ g, Ok g → |streamVal fun t => (value g t).val| ≤ 1)
    (hdn : primary = false → ∀ g, Ok g → ∀ l < rounds,
      |streamVal fun t => (detector g l t).val| ≤ 1)
    (hD : 8 ≤ D) (hWB : 16 * (2 * B + 1) ≤ W)
    (hB : J / 4 + 24 ≤ B) (hJ : J' + exprNeed (copyExpr primary rounds) ≤ J) :
    DigitProc P w W G pl (ix []) Ok
      (fun g t => (copyDigits primary rounds (value g) (detector g) t).val) J' D
      (b + exprCost D (copyExpr primary rounds)) :=
  Compiled.digitProc (x := fun g o => o.elim (value g) (detector g))
    (L := fun o => ∀ l, o = some l → primary = false ∧ l < rounds)
    (fun o ho => match o, ho with
      | none, _ => hvalue
      | some l, ho => hdet (ho l rfl).1 l (ho l rfl).2)
    hD (fun _ hg _ hj => hvalue.width_write_le hg hj) hWB hB _ [] J'
    (plain_copyExpr primary rounds) hc
    (fun g hg => valid_copyExpr primary (hvn g hg) fun hp => hdn hp g hg) hJ

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
