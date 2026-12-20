/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadColumns
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadEnergy
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutScore
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native admission from the eight raw payload guesses

The first bank reads the rectangle, emits the announced widths, and scores that same row.
The second compares the signed rational energy with integer arithmetic. An oversized column
rejects before scoring. Every cell outside
the eight output words is preserved. The output row contains the header plus each legal
payload length and just the header for each oversized length.

## Main definitions

* `code` reads the eight guesses in a low register bank and checks energy in a high bank.
* `result` is the Boolean verdict register.

## Main results

* `exec` decides payload legality in at most 173 steps under the stated word bounds.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadAdmission

open WordRAM SixPartyLayout

private abbrev low : Fin 10 → Fin 24 := Fin.castAdd 14
private abbrev high : Fin 14 → Fin 24 := Fin.natAdd 10
private abbrev readPtr : Fin 24 := 0
private abbrev dest : Fin 24 := 1
private abbrev scoreLeft : Fin 24 := 4
private abbrev scoreRight : Fin 24 := 5
private abbrev rect : Fin 24 := 7
private abbrev first : Fin 24 := 12
private abbrev second : Fin 24 := 13
private abbrev zero : Fin 24 := 22
/-- Verdict of the complete rectangle and energy test. -/
abbrev result : Fin 24 := 23

private def setup : Code .exact 24 := ram_exact[result ← dest; zero ← #0]
private def rewind : Code .exact 24 := ram_exact[readPtr ← result]
private def handoff : Code .exact 24 := ram_exact[first ← scoreRight; second ← scoreLeft]
private def compare : Code .exact 24 :=
  .seq rewind (.seq (NativeLayout.pair.rename low)
    (.seq handoff (NativePayloadEnergy.code.rename high)))
private def reject : Code .exact 24 := ram_exact[result ← #0]

/-- Read and check the guessed payload row, rejecting oversized columns before scoring. -/
def code : Code .exact 24 :=
  .seq setup (.seq (NativePayloadColumns.code.rename low) (.branch (.eq rect zero) reject compare))

private theorem high_eq {x y : Data 24}
    (keep : ∀ i, (∀ j, low j ≠ i) → y.regs i = x.regs i)
    (i : Fin 24) (hi : 10 ≤ i.val := by decide) : y.regs i = x.regs i :=
  keep i fun j eq => by have := congrArg Fin.val eq; change j.val = i.val at this; omega

private def EnergyArgs (old : Demand → ℕ) (pos neg den A : ℕ) (x : Data 24) : Prop :=
  x.regs 10 = old .ab ∧ x.regs 11 = old .cd ∧ x.regs 14 = pos ∧ x.regs 15 = neg ∧
    x.regs 16 = den ∧ x.regs 17 = A

private theorem compare_exec {w p pos neg den A : ℕ} (old : Demand → ℕ) (width : Supply → ℕ)
    (x : Data 24) (ptrAt : x.regs result = p) (args : EnergyArgs old pos neg den A x)
    (row : ∀ j : Fin 8, x.mem (p + j.val) = width (supplyOrder j))
    (room : Fits w (p + 8)) (hd : 0 < den) (big : Fits w 80) (df : Fits w (demandScore old))
    (lf : Fits w (31 * den * (layoutScore true width + layoutScore false width) +
      80 * neg * demandScore old)) (rf : Fits w (80 * pos * demandScore old + 80 * den * A)) :
    ∃ y, ExecWithin w compare x y 75 ∧ y.mem = x.mem ∧
      y.regs result = (energyCheck pos neg den A old width).toNat := by
  let z := x.set readPtr (x.regs result)
  have prep : ExecWithin w rewind x z 1 := by
    wram_exec [rewind]
  have scoreFit (b : Bool) : Fits w (layoutScore b width) := by
    have mul := Nat.le_mul_of_pos_left (layoutScore true width + layoutScore false width)
      (show 0 < 31 * den by positivity)
    cases b <;> exact lf.of_le (by omega)
  have scores := NativeLayout.pair_exec width (z.comap low) ptrAt row room
    (big.of_le (by decide)) scoreFit
  obtain ⟨s, scan, ⟨sm, sl, sr⟩, keep⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 10 14) scores
  let a := (s.set first (s.regs scoreRight)).set second (s.regs scoreLeft)
  have transfer : ExecWithin w handoff s a 2 := by
    wram_exec [handoff]
  obtain ⟨ab, cd, plus, minus, divisor, allowance⟩ := args
  have energy := NativePayloadEnergy.exec old width (a.comap high) ((high_eq keep 10).trans ab)
    ((high_eq keep 11).trans cd) sr sl
    ((high_eq keep 14).trans plus) ((high_eq keep 15).trans minus)
    ((high_eq keep 16).trans divisor) ((high_eq keep 17).trans allowance) hd big df lf rf
  obtain ⟨y, test, ⟨ym, answer⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 14 10) energy
  exact ⟨y, prep.seq (scan.seq (transfer.seq test)), ym.trans sm,
    answer.trans (congrArg Bool.toNat (energyCheck_eq_admitsWidths hd old width).symm)⟩

/-- Decide legality on arbitrary guesses. The width and score budgets depend only on
the public rectangle and demand lengths. The eight emitted widths are available to later stages. -/
theorem exec {w input output pos neg den A u power bound : ℕ} (old : Demand → ℕ) (x : Data 24)
    (srcAt : x.regs 0 = input) (dstAt : x.regs 1 = output) (headerAt : x.regs 2 = u * power)
    (boundAt : x.regs 3 = u * bound) (ab : x.regs 10 = old .ab) (cd : x.regs 11 = old .cd)
    (plus : x.regs 14 = pos) (minus : x.regs 15 = neg) (divisor : x.regs 16 = den)
    (allowance : x.regs 17 = A) (hd : 0 < den) (before : input + 8 ≤ output)
    (space : Fits w (output + 8)) (big : Fits w 80) :
    let W := u * power + u * bound
    let D := demandScore old
    let words (j : Fin 8) := x.mem (input + j.val)
    Fits w D → Fits w (31 * den * (82 * W ^ 2) + 80 * neg * D) →
    Fits w (80 * pos * D + 80 * den * A) →
    ∃ y, ExecWithin w code x y 173 ∧
      (y.regs result = 1 ↔ LegalPayload pos neg den A u power bound old words) ∧
      (y.regs result = 0 ∨ y.regs result = 1) ∧
      (∀ j : Fin 8, y.mem (output + j.val) =
        u * power + if words j ≤ u * bound then words j else 0) ∧
      ∀ k, k < output ∨ output + 8 ≤ k → y.mem k = x.mem k := by
  intro W D words df lf rf
  have wf : Fits w W := by
    have hs := Nat.le_mul_of_pos_left (82 * W ^ 2) (show 0 < 31 * den by positivity)
    exact lf.of_le (by have := Nat.le_self_pow (by decide : 2 ≠ 0) W; omega)
  let a := (x.set result (x.regs dest)).set zero 0
  have prep : ExecWithin w setup x a 2 := by
    wram_exec [setup]
  have columns := NativePayloadColumns.exec (a.comap low) srcAt dstAt headerAt boundAt
    before space wf
  obtain ⟨z, read, ⟨accepted, bit, row, frame⟩, keep⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 10 14) columns
  have zr : z.regs zero = 0 := high_eq keep zero
  change z.regs rect = 1 ↔ ∀ j, words j ≤ u * bound at accepted
  change z.regs rect = 0 ∨ z.regs rect = 1 at bit
  rcases bit with fail | pass
  · have failCond : (Cond.eq rect zero).Holds z := fail.trans zr.symm
    have stop : ∃ y, ExecWithin w reject z y 1 ∧ y.regs result = 0 ∧ y.mem = z.mem := by
      wram_exec [reject]
      exact ⟨rfl, rfl⟩
    obtain ⟨y, stopped, ans, mem⟩ := stop
    refine ⟨y, (prep.seq (read.seq (ExecWithin.branch_pos (neg := compare) failCond stopped))).mono
      (by decide), ?_, .inl ans, fun j => (congrFun mem _).trans (row j),
      fun k hk => (congrFun mem _).trans (frame k hk)⟩
    constructor
    · omega
    · intro legal
      have := accepted.mpr legal.1
      omega
  · have ok := accepted.mp pass
    let width := announcedWidth u power words
    have bounded (e : Supply) : width e ≤ W := Nat.add_le_add_left (ok _) _
    have cols (j : Fin 8) : z.mem (output + j.val) = width (supplyOrder j) := by
      apply (row j).trans
      change u * power + (if words j ≤ u * bound then words j else 0) = _
      simp [width, announcedWidth, ok j]
    have scoreLe (b : Bool) : layoutScore b width ≤ 41 * W ^ 2 := by
      cases b <;> exact groupScore_le (bounded _) (bounded _) (bounded _) (bounded _)
    have sumLe : layoutScore true width + layoutScore false width ≤ 82 * W ^ 2 := by
      have := scoreLe true
      have := scoreLe false
      omega
    have supply := Nat.mul_le_mul_left (31 * den) sumLe
    have args : EnergyArgs old pos neg den A z :=
      ⟨(high_eq keep 10).trans ab, (high_eq keep 11).trans cd, (high_eq keep 14).trans plus,
        (high_eq keep 15).trans minus, (high_eq keep 16).trans divisor,
        (high_eq keep 17).trans allowance⟩
    obtain ⟨y, test, mem, ans⟩ := compare_exec old width z ((high_eq keep result).trans dstAt) args
      cols space hd big df (lf.of_le (Nat.add_le_add_right supply _)) rf
    have cont : ¬(Cond.eq rect zero).Holds z := by change z.regs rect ≠ z.regs zero; omega
    have run := prep.seq (read.seq (ExecWithin.branch_neg (pos := reject) cont test))
    refine ⟨y, run, ?_, ?_,
      fun j => (congrFun mem _).trans (row j), fun k hk => (congrFun mem _).trans (frame k hk)⟩
    · change _ ↔ (∀ j, words j ≤ u * bound) ∧ energyCheck pos neg den A old width = true
      rw [ans]
      cases energyCheck pos neg den A old width <;> simp [ok]
    · rw [ans]
      cases energyCheck pos neg den A old width <;> decide

end Cslib.Circuits.Frontier.ShrinkPacking.NativePayloadAdmission
