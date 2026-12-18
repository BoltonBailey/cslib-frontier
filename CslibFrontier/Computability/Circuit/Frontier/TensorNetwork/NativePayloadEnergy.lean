/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native energy admission of a guessed shrinking payload

The program reads two demand widths, the two layout scores and four rate parameters
from registers 0 through 7. It compares the two sides after clearing a positive denominator.
Given room for 80, the demand score and the two final sides, `exec` proves that the comparison
finishes within 21 steps, leaves memory unchanged and accepts equality.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadEnergy

open WordRAM SixPartyLayout

private abbrev ab : Fin 14 := 0
private abbrev cd : Fin 14 := 1
private abbrev first : Fin 14 := 2
private abbrev second : Fin 14 := 3
private abbrev positive : Fin 14 := 4
private abbrev negative : Fin 14 := 5
private abbrev divisor : Fin 14 := 6
private abbrev allowance : Fin 14 := 7
private abbrev coeff : Fin 14 := 8
private abbrev lhs : Fin 14 := 9
private abbrev rhs : Fin 14 := 10
private abbrev demand : Fin 14 := 11
private abbrev tmp : Fin 14 := 12
/-- Register holding the Boolean result of the rational energy test. -/
abbrev result : Fin 14 := 13

/-- A fixed exact program for any signed slope with nonzero public denominator. -/
def code : Code .exact 14 :=
  ram_exact[lhs ← first + second; lhs ← divisor * lhs; coeff ← #31; lhs ← coeff * lhs;
    demand ← ab * ab; coeff ← #3; demand ← coeff * demand; tmp ← cd * cd; demand ← demand + tmp;
    coeff ← #80; tmp ← negative * demand; tmp ← coeff * tmp; lhs ← lhs + tmp;
    tmp ← positive * demand; rhs ← coeff * tmp; tmp ← divisor * allowance; tmp ← coeff * tmp;
    rhs ← rhs + tmp; if rhs < lhs then [result ← #0] else [result ← #1]]

/-- Word-sized final sides and the demand score suffice even when either part of the
rate vanishes. Equality is accepted, exactly as in the original rational test. -/
theorem exec {w pos neg den A : ℕ} (old : Demand → ℕ) (width : Supply → ℕ) (x : Data 14)
    (ha : x.regs 0 = old .ab) (hb : x.regs 1 = old .cd)
    (hf : x.regs 2 = layoutScore true width) (hs : x.regs 3 = layoutScore false width)
    (hp : x.regs 4 = pos) (hn : x.regs 5 = neg) (hd : x.regs 6 = den) (hA : x.regs 7 = A)
    (posD : 0 < den) (constFit : Fits w 80) (demandFit : Fits w (demandScore old))
    (leftFit : Fits w (31 * den * (layoutScore true width + layoutScore false width) +
      80 * neg * demandScore old)) (rightFit : Fits w (80 * pos * demandScore old + 80 * den * A)) :
    ∃ y, ExecWithin w code x y 21 ∧ y.mem = x.mem ∧
      y.regs result = (admitsWidths (((pos : ℚ) - neg) / den) A old width).toNat := by
  let s := layoutScore true width + layoutScore false width
  let d := demandScore old
  let l := 31 * (den * s) + 80 * (neg * d)
  let r := 80 * (pos * d) + 80 * (den * A)
  have wl : Fits w l := by simpa only [l, s, d, Nat.mul_assoc] using leftFit
  have wr : Fits w r := by simpa only [r, d, Nat.mul_assoc] using rightFit
  have ls (i : ℕ) (h : i ≤ l) := wl.of_le h
  have rs (i : ℕ) (h : i ≤ r) := wr.of_le h
  have ds (i : ℕ) (h : i ≤ d) := demandFit.of_le h
  have a2 := ds (old .ab * old .ab) (by simp only [d, demandScore, sq]; omega)
  have a3 := ds (3 * (old .ab * old .ab)) (by simp only [d, demandScore, sq]; omega)
  have b2 := ds (old .cd * old .cd) (by simp only [d, demandScore, sq]; omega)
  have deq : 3 * (old .ab * old .ab) + old .cd * old .cd = d := by simp [d, demandScore, sq]
  have sf := ls s (by have := Nat.le_mul_of_pos_left s posD; dsimp only [l]; omega)
  have m := ls (den * s) (by dsimp only [l]; omega)
  have m31 := ls (31 * (den * s)) (by dsimp only [l]; omega)
  have nd := ls (neg * d) (by dsimp only [l]; omega)
  have n80 := ls (80 * (neg * d)) (by dsimp only [l]; omega)
  have pd := rs (pos * d) (by dsimp only [r]; omega)
  have p80 := rs (80 * (pos * d)) (by dsimp only [r]; omega)
  have da := rs (den * A) (by dsimp only [r]; omega)
  have a80 := rs (80 * (den * A)) (by dsimp only [r]; omega)
  have value : admitsWidths (((pos : ℚ) - neg) / den) A old width = decide (l ≤ r) := by
    rw [← energyCheck_eq_admitsWidths posD]
    simp only [energyCheck, l, r, s, d, Nat.mul_assoc]
  rw [value]
  wram_exec [code, ha, hb, hf, hs, hp, hn, hd, hA, sf, m, m31, a2, a3, b2, deq, demandFit,
    nd, n80, wl, pd, p80, da, a80, wr, constFit, constFit.of_le (by decide : 31 ≤ 80),
    constFit.of_le (by decide : 3 ≤ 80), constFit.of_le (by decide : 1 ≤ 80), s, l, r]
  · exact ⟨rfl, by rw [decide_eq_false (show ¬l ≤ r from Nat.not_le_of_gt hc)]; rfl⟩
  · exact ⟨rfl, by rw [decide_eq_true (show l ≤ r from Nat.le_of_not_gt hc)]; rfl⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadEnergy
